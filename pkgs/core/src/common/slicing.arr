#|
  Copyright (C) 2025 ironmoon <me@ironmoon.dev>

  This file is part of pyret-autograder.

  pyret-autograder is free software: you can redistribute it and/or modify it
  under the terms of the GNU Lesser General Public License as published by the
  Free Software Foundation, either version 3 of the License, or (at your option)
  any later version.

  pyret-autograder is distributed in the hope that it will be useful, but
  WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
  FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General Public License
  for more details.

  You should have received a copy of the GNU Lesser General Public License
  with pyret-autograder. If not, see <http://www.gnu.org/licenses/>.
|#
import ast as A
import lists as L
import string-dict as SD
import npm("pyret-lang", "../../src/arr/compiler/name-index.arr") as NI

provide:
  compose-alt-impl,
  with-types-of
end

data Statement:
  | statement(expr :: A.Expr, binds :: List<String>, uses :: List<String>)
end

fun keys-used-in(index :: NI.NameIndex, l :: A.Loc) -> List<String>:
  for L.filter-map(s from raw-array-to-list(index.sites)):
    if l.contains(s.l): some(s.atom.key()) else: none end
  end
end

fun keys-bound-in(index :: NI.NameIndex, l :: A.Loc) -> List<String>:
  for filter(k from index.definitions.keys-list()):
    index.definitions.get-value(k).any(l.contains(_))
  end
end

fun key-bound-at(index :: NI.NameIndex, l :: A.Loc) -> Option<String>:
  L.find(lam(k): index.definitions.get-value(k).member(l) end, index.definitions.keys-list())
end

fun key-locs(index :: NI.NameIndex, key :: String) -> List<A.Loc>:
  doc: "Where key is bound and where it is looked up."
  index.written.get(key).or-else(empty)
end

fun statements(program :: A.Program, index :: NI.NameIndex) -> List<Statement>:
  for map(e from program.block.stmts):
    statement(e, keys-bound-in(index, e.l), keys-used-in(index, e.l))
  end
end

fun binding(stmts :: List<Statement>, keys :: List<String>) -> List<Number>:
  doc: "The statements that bind any of the keys."
  for L.filter-map(i from range(0, stmts.length())):
    if stmts.get(i).binds.any(keys.member(_)): some(i) else: none end
  end
end

fun reach(stmts :: List<Statement>, roots :: List<Number>, without :: List<Number>) -> List<Number>:
  doc: ```
       The statements reachable from roots, in source order, never entering
       one in `without`. A statement brings the statements binding what it
       uses, and the others binding what it binds (a contract and its fun).
       ```
  fun go(todo :: List<Number>, seen :: List<Number>) -> List<Number>:
    cases(List) todo:
      | empty => seen
      | link(i, rest) =>
        if seen.member(i) or without.member(i): go(rest, seen)
        else: go(binding(stmts, stmts.get(i).uses + stmts.get(i).binds) + rest, link(i, seen))
        end
    end
  end
  go(roots, empty).sort()
end

fun fun-named(stmts :: List<Statement>, fun-name :: String) -> Option<Number>:
  for L.find(i from range(0, stmts.length())):
    e = stmts.get(i).expr
    A.is-s-fun(e) and (e.name == fun-name)
  end
end

fun bind-names(b :: A.Bind) -> List<{String; A.Loc}>:
  cases(A.Bind) b:
    | s-bind(_, _, id, _) => if A.is-s-name(id): [list: {id.s; id.l}] else: empty end
    | s-tuple-bind(_, fields, as-name) =>
      for fold(acc from as-name.and-then(bind-names).or-else(empty), f from fields):
        bind-names(f) + acc
      end
  end
end

fun value-names(e :: A.Expr) -> List<{String; A.Loc}>:
  doc: "The value names a top-level statement binds, each with its binder's loc."
  cases(A.Expr) e:
    | s-fun(_, name-l, name, _, _, _, _, _, _, _, _) => [list: {name; name-l}]
    | s-let(_, b, _, _) => bind-names(b)
    | s-var(_, b, _) => bind-names(b)
    | s-rec(_, b, _) => bind-names(b)
    | else => empty
  end
end

fun names-of(exprs :: List<A.Expr>) -> List<{String; A.Loc}>:
  for fold(acc from empty, e from exprs): value-names(e) + acc end
end

fun type-name(e :: A.Expr) -> Option<String>:
  doc: "The type a top-level data, type or newtype statement defines."
  cases(A.Expr) e:
    | s-data(_, _, name, _, _, _, _, _, _) => some(name)
    | s-type(_, name, _, _) => some(name.toname())
    | s-newtype(_, name, _) => some(name.toname())
    | else => none
  end
end

fun fresh(name :: String, taken :: List<String>) -> String:
  candidate = name + "-alt"
  if taken.member(candidate): fresh(candidate, taken) else: candidate end
end

fun renamer(new-names :: SD.StringDict<String>):
  doc: "Renames each name and fun whose loc's key new-names holds."
  A.default-map-visitor.{
    method s-name(self, l, s): A.s-name(l, new-names.get(l.key()).or-else(s)) end,
    method s-fun(self, l, name-l, name, params, args, ann, doc, body, _check-loc, _check, blocky):
      A.s-fun(l, name-l, new-names.get(name-l.key()).or-else(name), params, args.map(_.visit(self)), ann.visit(self),
        doc, body.visit(self), _check-loc, self.option(_check), blocky)
    end
  }
end

fun merge-imports(first :: List<A.Import>, second :: List<A.Import>) -> List<A.Import>:
  doc: "first, then the imports of second that first lacks, locs aside."
  plain = first.map(_.visit(A.dummy-loc-visitor))
  first + second.filter(lam(i): not(plain.member(i.visit(A.dummy-loc-visitor))) end)
end

fun tested-statements(s :: List<Statement>, index :: NI.NameIndex, sf :: Number) -> List<Number>:
  doc: ```
       The student's statements their where block on statement sf reaches,
       never through sf or its contract.
       ```
  tested = cases(Option) s.get(sf).expr._check:
    | none => empty
    | some(c) => binding(s, keys-used-in(index, c.l))
  end
  reach(s, tested, binding(s, s.get(sf).binds))
end

fun clash-renames(
  alt-exprs :: List<A.Expr>, student-exprs :: List<A.Expr>, alt-index :: NI.NameIndex, fun-name :: String
) -> SD.StringDict<String>:
  doc: ```
       New names, by loc key, for each value name both the alt impl's and the
       student's statements bind, fun-name aside, at every site of the alt
       impl's binding.
       ```
  student-names = names-of(student-exprs).map(lam(p): p.{0} end)
  alt-names = names-of(alt-exprs)
  taken = student-names + alt-names.map(lam(p): p.{0} end)
  for fold(renames from [SD.string-dict:], {n; l} from alt-names):
    if (n == fun-name) or not(student-names.member(n)): renames
    else:
      new-name = fresh(n, taken)
      locs = key-bound-at(alt-index, l).and-then(key-locs(alt-index, _)).or-else(empty)
      for fold(shadow renames from renames, loc from locs): renames.set(loc.key(), new-name) end
    end
  end
end

fun with-where(f :: A.Expr, donor :: Option<A.Expr>) -> A.Expr:
  doc: "The fun f at the fun donor's loc with donor's where block, or with no where block."
  cases(Option) donor:
    | none => A.s-fun(f.l, f.name-l, f.name, f.params, f.args, f.ann, f.doc, f.body, none, none, f.blocky)
    | some(g) => A.s-fun(g.l, g.name-l, f.name, f.params, f.args, f.ann, f.doc, f.body, g._check-loc, g._check, f.blocky)
  end
end

fun names-used(exprs :: List<A.Expr>) -> List<String> block:
  doc: "Every name the statements mention as an identifier or in an annotation."
  var found = empty
  collect = A.default-iter-visitor.{
    method s-name(self, l, s) block:
      found := link(s, found)
      true
    end,
    method a-name(self, l, id) block:
      found := link(id.toname(), found)
      true
    end
  }
  for each(e from exprs): e.visit(collect) end
  found
end

fun type-defined-names(e :: A.Expr) -> List<String>:
  doc: "The names a data, type or newtype statement defines: types, constructors and their predicates."
  cases(A.Expr) e:
    | s-data(_, _, name, _, _, variants, _, _, _) =>
      for fold(acc from [list: name, "is-" + name], v from variants): link(v.name, link("is-" + v.name, acc)) end
    | s-type(_, name, _, _) => [list: name.toname()]
    | s-newtype(_, name, namet) => [list: name.toname(), namet.toname()]
    | else => empty
  end
end

fun with-types-of(alt-impl :: A.Program, student :: A.Program) -> A.Program:
  doc: ```
       alt-impl, after the student's data, type and newtype statements that it
       names (by type, constructor or predicate) and doesn't define itself,
       and those they name in turn, with the student's imports added: an alt
       impl may be a fragment over the data definitions of the starter file
       the student filled in. No other student statement is added.
       ```
  own = L.filter-map(type-name, alt-impl.block.stmts)
  candidates = for filter(e from student.block.stmts):
    type-name(e).and-then(lam(t): not(own.member(t)) end).or-else(false)
  end
  fun close(used :: List<String>, chosen :: List<A.Expr>) -> List<A.Expr>:
    more = for filter(e from candidates):
      not(chosen.member(e)) and type-defined-names(e).any(used.member(_))
    end
    if is-empty(more): chosen else: close(used + names-used(more), chosen + more) end
  end
  borrowed = close(names-used(alt-impl.block.stmts), empty)
  A.s-program(alt-impl.l, alt-impl._use, alt-impl._provide, alt-impl.provided-types, alt-impl.provides,
    merge-imports(alt-impl.imports, student.imports),
    A.s-block(alt-impl.block.l, candidates.filter(borrowed.member(_)) + alt-impl.block.stmts))
end

fun compose-alt-impl(
  student :: A.Program, student-index :: NI.NameIndex,
  alt-impl :: A.Program, alt-index :: NI.NameIndex,
  fun-name :: String
) -> Option<A.Program>:
  doc: ```
       The program an alternate implementation of fun-name runs as: the alt
       impl's top-level statements its fun-name reaches, then the student's
       top-level statements their where block on fun-name reaches, in their
       order, with the alt impl's fun-name in the place, loc and where block
       of the student's. A type both define is the alt impl's. A value name
       both define is renamed in the alt impl's statements. None when the alt
       impl has no top-level fun-name.
       ```
  s = statements(student, student-index)
  a = statements(alt-impl, alt-index)
  fun-named(a, fun-name).and-then(lam(af):
    alt-exprs = reach(a, [list: af], empty).map(lam(i): a.get(i).expr end)
    alt-types = L.filter-map(type-name, alt-exprs)
    student-fun = fun-named(s, fun-name)
    kept = for filter(i from student-fun.and-then(tested-statements(s, student-index, _)).or-else(empty)):
      not(type-name(s.get(i).expr).and-then(alt-types.member(_)).or-else(false))
    end
    student-exprs = kept.map(lam(i): s.get(i).expr end)
    renamed = alt-exprs.map(_.visit(renamer(clash-renames(alt-exprs, student-exprs, alt-index, fun-name))))
    is-fun = lam(e): A.is-s-fun(e) and (e.name == fun-name) end
    body = cases(Option) student-fun:
      | none => renamed.map(lam(e): if is-fun(e): with-where(e, none) else: e end end)
      | some(sf) =>
        alt-fun = with-where(renamed.find(is-fun).value, some(s.get(sf).expr))
        renamed.filter(lam(e): not(is-fun(e)) end)
          + link(sf, kept).sort().map(lam(i): if i == sf: alt-fun else: s.get(i).expr end end)
    end
    A.s-program(student.l, student._use, A.s-provide-none(student.l), A.s-provide-types-none(student.l),
      empty, merge-imports(alt-impl.imports, student.imports), A.s-block(student.block.l, body))
  end)
end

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
import file("../meta/path-utils.arr") as P
import file("../../src/common/tmp-poc.arr") as AAAA
include either

fun top-level-names(program :: A.Program) -> List<String>:
  for map(e from program.block.stmts):
    cases(A.Expr) e:
      | s-fun(_, _, name, _, _, _, _, _, _, _, _) => name
      | s-let(_, b, _, _) => b.id.toname()
      | else => "other"
    end
  end
end

check "an alt impl runs on its own helpers, the student's tests on theirs":
  cases (Either) AAAA.tmp-run-with-alternate-impl(P.file("slice-student.arr"), P.file("slice-wheat.arr"), "double") block:
    | left(err) => raise(AAAA.tmp-fmt-ai-err(err))
    | right({passed; total; _; program}) =>
      {passed; total} is {3; 3}
      top-level-names(program()) is [list: "twice-alt", "twice", "two", "double"]
  end
end

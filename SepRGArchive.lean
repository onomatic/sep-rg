import SepRGArchive.ParLiberation
import SepRGArchive.CylLiberation
import SepRGArchive.Constrainer
import SepRGArchive.ConstrainerAlg

/-!
# Archive

Superseded work on liberation and the constrainer reading, kept compiling for reference, outside
the `SepRG` import. Liberation is now an axiomatic structure of the rely-guarantee algebra
(`RGAlgebra.Liberation`), with the runs model as an instance; local variable blocks are
`RGAlgebra.LocalVar`.

* `ParLiberation` : liberation from `∥` in the trace model, with remainders closed under
  agreement; it only relabels steps.
* `CylLiberation` : the same with remainders blind to the focus, where it liberates state.
* `Constrainer` : the constrainer reading over runs, and Meinicke and Hayes's local variable law
  for it.
* `ConstrainerAlg` : the constrainer reading in the algebra.
-/

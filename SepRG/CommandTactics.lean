import RGAlgebra
import SepAlg.Tactic

/-!
# The entailment tactics on commands

The tactics of `SepAlg.Tactic` are lattice-theoretic: `ac_cancel` needs a monotone, associative,
commutative operator (`MonoOp`), `residuate` and `res_mp` a residual (`Residuated`), and names
(`x ∷ A`) and `grw_in` nothing more than the order. So they apply to the commands of a
rely-guarantee algebra as they do to assertions. Parallel composition `∥` and weak conjunction `⋒`
are monotone, associative and commutative, with units `skip` and `chaos`, and commands form a
completely distributive lattice, so a frame, in which Heyting implication `⇨` is the residual of
`⊓` (`Residuated.himp`). This file registers the two operators.
-/

namespace RGAlgebra

open SepAlg RelyGuaranteeAlgebra

variable {C : Type*} [RelyGuaranteeAlgebra C]

instance : MonoOp (par : C → C → C) := ⟨par_mono⟩

instance : MonoOp (conj : C → C → C) := ⟨conj_mono⟩

end RGAlgebra

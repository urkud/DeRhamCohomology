import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Alternatization as a continuous linear map

Mathlib provides `ContinuousMultilinearMap.alternatization` as an `AddMonoidHom`.  Here we upgrade
it to a continuous linear map `ContinuousMultilinearMap.alternatizationL`, and, over a field of
characteristic zero, we divide it by `(Fintype.card ι)!` to obtain a continuous linear projection
`ContinuousMultilinearMap.alternatizationProj` of continuous multilinear maps onto continuous
alternating maps.

The main point of the projection is that it is a *continuous linear left inverse* of the inclusion
`ContinuousAlternatingMap.toContinuousMultilinearMapCLM`; this makes it possible to transfer
differentiability/analyticity statements about maps taking values in continuous multilinear maps to
statements about maps taking values in continuous alternating maps.
-/

noncomputable section

open Equiv (Perm)

namespace ContinuousMultilinearMap

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `ContinuousMultilinearMap.alternatization` as a continuous linear map. -/
def alternatizationL :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F →L[𝕜] E [⋀^ι]→L[𝕜] F :=
  ContinuousAlternatingMap.liftCLM
    (∑ σ : Perm ι, (Equiv.Perm.sign σ : ℤ) •
      ((domDomCongrₗᵢ 𝕜 E F σ).toLinearIsometry.toContinuousLinearMap)) <| by
    intro T v i j hv hne
    have h : (∑ σ : Perm ι, (Equiv.Perm.sign σ : ℤ) •
        ((domDomCongrₗᵢ 𝕜 E F σ).toLinearIsometry.toContinuousLinearMap)) T v
        = alternatization T v := by
      simp [alternatization_apply_apply, domDomCongrₗᵢ, domDomCongrEquiv, Units.smul_def,
        Function.comp_def]
    rw [h]
    exact (alternatization T).map_eq_zero_of_eq v hv hne

@[simp]
theorem alternatizationL_apply (T : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :
    alternatizationL 𝕜 E F T = alternatization T := by
  ext v
  simp [alternatizationL, alternatization_apply_apply, domDomCongrₗᵢ, domDomCongrEquiv,
    Units.smul_def, Function.comp_def]

variable {𝕜 E F}

/-- Alternatizing a continuous alternating map multiplies it by `(Fintype.card ι)!`. -/
theorem alternatization_toContinuousMultilinearMap (g : E [⋀^ι]→L[𝕜] F) :
    alternatization g.toContinuousMultilinearMap = (Nat.factorial (Fintype.card ι)) • g := by
  ext v
  rw [alternatization_apply_apply]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  rw [Finset.sum_congr rfl (fun σ _ ↦ by
    rw [show (g (v ∘ σ)) = Equiv.Perm.sign σ • g v from g.map_perm v σ])]
  simp [Fintype.card_perm, smul_smul]

variable (𝕜 E F) [CharZero 𝕜]

/-- The continuous linear projection of continuous multilinear maps onto continuous alternating
maps, given by alternatization divided by `(Fintype.card ι)!`.  It is a left inverse of the
inclusion `ContinuousAlternatingMap.toContinuousMultilinearMapCLM`, see
`ContinuousMultilinearMap.alternatizationProj_toContinuousMultilinearMap`. -/
def alternatizationProj :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F →L[𝕜] E [⋀^ι]→L[𝕜] F :=
  ((Nat.factorial (Fintype.card ι) : 𝕜)⁻¹) • alternatizationL 𝕜 E F

@[simp]
theorem alternatizationProj_toContinuousMultilinearMap (g : E [⋀^ι]→L[𝕜] F) :
    alternatizationProj 𝕜 E F g.toContinuousMultilinearMap = g := by
  rw [alternatizationProj, ContinuousLinearMap.smul_apply, alternatizationL_apply,
    alternatization_toContinuousMultilinearMap, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀]
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

end ContinuousMultilinearMap

import Mathlib.Analysis.Normed.Module.Multilinear.Basic

noncomputable section
suppress_compilation

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι : Type*} [Fintype ι]
  {E : ι → Type*} [(i : ι) → SeminormedAddCommGroup (E i)] [(i : ι) → NormedSpace 𝕜 (E i)]
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {G' : Type*} [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']

def LinearIsometryEquiv.flipMultilinear :
    (G →L[𝕜] ContinuousMultilinearMap 𝕜 E G') ≃ₗᵢ[𝕜]
      (ContinuousMultilinearMap 𝕜 E (G →L[𝕜] G')) where
  __ := ContinuousLinearMap.flipMultilinearEquivₗ 𝕜 E G G'
  norm_map' := fun f => by
    -- `‖f.flipMultilinear‖ = ‖f‖`: both directions follow from `‖f.flipMultilinear m x‖ = ‖f x m‖`
    -- and the respective operator-norm bounds.
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg f) fun m => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      calc ‖f.flipMultilinear m x‖ = ‖f x m‖ := rfl
        _ ≤ ‖f x‖ * ∏ i, ‖m i‖ := (f x).le_opNorm m
        _ ≤ (‖f‖ * ‖x‖) * ∏ i, ‖m i‖ := by gcongr; exact f.le_opNorm x
        _ = (‖f‖ * ∏ i, ‖m i‖) * ‖x‖ := by ring
    · show ‖f‖ ≤ ‖f.flipMultilinear‖
      refine ContinuousLinearMap.opNorm_le_bound f (norm_nonneg f.flipMultilinear) fun x => ?_
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
      calc ‖f x m‖ = ‖f.flipMultilinear m x‖ := rfl
        _ ≤ ‖f.flipMultilinear m‖ * ‖x‖ := (f.flipMultilinear m).le_opNorm x
        _ ≤ (‖f.flipMultilinear‖ * ∏ i, ‖m i‖) * ‖x‖ := by
              gcongr; exact f.flipMultilinear.le_opNorm m
        _ = (‖f.flipMultilinear‖ * ‖x‖) * ∏ i, ‖m i‖ := by ring

namespace ContinuousMultilinearMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {N' : Type*} [NormedAddCommGroup N'] [NormedSpace 𝕜 N']
  {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
  {ι : Type*} [Fintype ι]
  {ι' : Type*} [Fintype ι']

def flipMultilinear (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) (ContinuousMultilinearMap 𝕜 (fun _ : ι' ↦ M') N)) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι' ↦ M') (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) :=
  MultilinearMap.mkContinuous
    { toFun := fun m =>
        MultilinearMap.mkContinuous
          { toFun := fun m' => f m' m
            map_update_add' := fun m' i x y => by rw [f.map_update_add m' i x y]; rfl
            map_update_smul' := fun m' i c x => by rw [f.map_update_smul m' i c x]; rfl }
          (‖f‖ * ∏ j, ‖m j‖)
          (fun m' => by
            calc ‖f m' m‖ ≤ ‖f m'‖ * ∏ j, ‖m j‖ := (f m').le_opNorm m
              _ ≤ (‖f‖ * ∏ i, ‖m' i‖) * ∏ j, ‖m j‖ := by gcongr; exact f.le_opNorm m'
              _ = (‖f‖ * ∏ j, ‖m j‖) * ∏ i, ‖m' i‖ := by ring)
      map_update_add' := fun m i x y => by ext m'; simp
      map_update_smul' := fun m i c x => by ext m'; simp }
    ‖f‖
    (fun m => ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m'' => by
      calc ‖f m'' m‖ ≤ ‖f m''‖ * ∏ j, ‖m j‖ := (f m'').le_opNorm m
        _ ≤ (‖f‖ * ∏ i, ‖m'' i‖) * ∏ j, ‖m j‖ := by gcongr; exact f.le_opNorm m''
        _ = (‖f‖ * ∏ j, ‖m j‖) * ∏ i, ‖m'' i‖ := by ring)

theorem flipMultilinear_apply (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M)
    (ContinuousMultilinearMap 𝕜 (fun _ : ι' ↦ M') N)) (m : ι → M) (m' : ι' → M') :
    f.flipMultilinear m' m = f m m' :=
  rfl

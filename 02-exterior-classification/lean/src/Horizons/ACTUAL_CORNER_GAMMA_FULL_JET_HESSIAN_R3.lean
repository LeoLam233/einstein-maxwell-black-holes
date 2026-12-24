import TOD6_HORIZON_ACTUAL_CORNER_GAMMA_JET_ENTRY_SMOOTH_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

def originalCornerAxisRead (i : Ix3) : SpaceModel →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Ix3 => ℝ) i

/-- Reconstruct the true full bilinear Hessian from its nine
fixed physical chart coefficients, in the genuine CLM topology. -/
def originalCornerGammaJetHessian (Γ : SpaceTimeModel → ConnectionSlot)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (J : OriginalCornerFirstJet) :
    OriginalCornerHessSlot :=
  ∑ i : Ix3, ∑ j : Ix3, originalCornerGammaJetEntry Γ L i j J •
    (originalCornerAxisRead i).smulRight (originalCornerAxisRead j)

private theorem original_corner_finite_smooth_sum {X Y T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Finset T) (f : T → X → Y)
    (h : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiff_const (c := (0:Y)))
  | @insert a E ha hE =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (hE (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem original_corner_gamma_scalar_fixed_slot_smooth {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → ℝ) (h : ContDiff ℝ ∞ f) (B : Y) :
    ContDiff ℝ ∞ (fun x => f x • B) :=
  h.smul contDiff_const

theorem original_corner_gamma_full_first_jet_hessian_is_smooth
    (Γ : SpaceTimeModel → ConnectionSlot) (hΓ : ContDiff ℝ ∞ Γ)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) :
    ContDiff ℝ ∞ (originalCornerGammaJetHessian Γ L) := by
  unfold originalCornerGammaJetHessian
  apply original_corner_finite_smooth_sum
  intro i _
  apply original_corner_finite_smooth_sum
  intro j _
  exact original_corner_gamma_scalar_fixed_slot_smooth _ (original_corner_gamma_first_jet_entry_is_smooth Γ hΓ L i j) _

theorem original_corner_gamma_first_jet_reads_true_full_Hessian
    (G : Cov2) (Γ : SpaceTimeModel → ConnectionSlot)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) (x : SpaceModel) (hC : ContDiffAt ℝ (1+1) b x)
    (hRead : Γ (normWedgeGraph L b x) = chartGamma G (normWedgeGraph L b x))
    (hTG : ∀ u v, normWedgeConormal L b x (immersionSecond G (normWedgeGraph L b) x u v) = 0) :
    fderiv ℝ (fderiv ℝ b) x = originalCornerGammaJetHessian Γ L (x,b x,fderiv ℝ b x) := by
  let H := fderiv ℝ (fderiv ℝ b) x
  have hEntry (i j : Ix3) : H (endUnitAxis i) (endUnitAxis j) =
      originalCornerGammaJetEntry Γ L i j (x,b x,fderiv ℝ b x) := by
    rw [norm_wedge_actual_hessian_from_totally_geodesic G L b x (endUnitAxis i) (endUnitAxis j) hC (hTG _ _)]
    unfold originalCornerGammaJetEntry
    change _ = -((L.symm (Γ (normWedgeGraph L b x)
      (normWedgeGraphTangent L b x (endUnitAxis i)) (normWedgeGraphTangent L b x (endUnitAxis j)))).1 -
      fderiv ℝ b x ((L.symm (Γ (normWedgeGraph L b x)
      (normWedgeGraphTangent L b x (endUnitAxis i)) (normWedgeGraphTangent L b x (endUnitAxis j)))).2))
    rw [hRead]
    rfl
  change H = _
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hEval : H u v =
      ∑ i : Ix3, ∑ j : Ix3, originalCornerGammaJetEntry Γ L i j (x,b x,fderiv ℝ b x) * (u i*v j) := by
    conv_lhs => rw [←sum_smul_endUnitAxis u,←sum_smul_endUnitAxis v]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hEntry]
    ring
  rw [hEval]
  unfold originalCornerGammaJetHessian
  simp only [sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,originalCornerAxisRead]
  rfl

end
end EMClassification
#print axioms EMClassification.original_corner_gamma_full_first_jet_hessian_is_smooth
#print axioms EMClassification.original_corner_gamma_first_jet_reads_true_full_Hessian

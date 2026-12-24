import TOD4_GRAPH_ACTUAL_OBSERVER_COVARIANT_SECOND_R2

/-! The original chart derivatives of the actual temporal observer
and the actual Christoffel coefficients are genuine vector/tensor
slots, not coordinatewise substitute operators. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

def actualGraphWrittenCoordinateBound (A : ℝ) (u : SpaceTimeModel) : Prop :=
  ∀ i : Ix4,|u i|≤A

theorem actualGraph_written_linear_bound
    (T : SpaceTimeModel→L[ℝ]SpaceTimeModel) (u : SpaceTimeModel)
    (A C : ℝ) (_hA : 0≤A) (hu : actualGraphWrittenCoordinateBound C u)
    (hT : ∀ i,actualGraphWrittenCoordinateBound A (T (eAxis i))) :
    actualGraphWrittenCoordinateBound (4*C*A) (T u) := by
  intro j
  have h := congrArg (fun v : SpaceTimeModel=>axisRead j (T v)) (sum_smul_eAxis u)
  have hW : T u j=∑ i : Ix4,u i*T (eAxis i) j := by
    change axisRead j (T (∑ i : Ix4,u i • eAxis i))=axisRead j (T u) at h
    rw [map_sum,map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    exact h.symm
  rw [hW]
  calc
    _ ≤ ∑ i : Ix4,|u i*T (eAxis i) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Ix4,(C*A) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hu i) (hT i j) (abs_nonneg _) ((abs_nonneg (u i)).trans (hu i))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem actualGraph_written_bilinear_bound
    (T : ConnectionSlot) (u v : SpaceTimeModel)
    (A C D : ℝ) (hA : 0≤A) (hD : 0≤D)
    (hu : actualGraphWrittenCoordinateBound C u) (hv : actualGraphWrittenCoordinateBound D v)
    (hT : ∀ i j,actualGraphWrittenCoordinateBound A (T (eAxis i) (eAxis j))) :
    actualGraphWrittenCoordinateBound (16*C*D*A) (T u v) := by
  let B : SpaceTimeModel→L[ℝ]SpaceTimeModel := T.flip v
  have h (i : Ix4) : actualGraphWrittenCoordinateBound (4*D*A) (B (eAxis i)) :=
    actualGraph_written_linear_bound (T (eAxis i)) v A D hA hv (hT i)
  have g := actualGraph_written_linear_bound B u (4*D*A) C (by positivity) hu h
  rw [show 4*C*(4*D*A)=16*C*D*A by ring] at g
  exact g

theorem actualGraph_christoffel_axes (G : Cov2) (x : SpaceTimeModel) (b c d : Ix4) :
    chartGamma G x (eAxis b) (eAxis c) d=christoffel G x d b c := by
  rw [chartGamma_coord]
  have H (i j : Ix4) : eAxis i j=(if j=i then 1 else 0) := rfl
  simp [H,mul_ite]

theorem actualGraph_christoffel_derivative_axes
    (G : Cov2) (x : SpaceTimeModel) (M : MetricConnectionAt G x) (a b c d : Ix4) :
    fderiv ℝ (chartGamma G) x (eAxis a) (eAxis b) (eAxis c) d=
      chartPartial (fun y=>christoffel G y d b c) x a := by
  let P : SpaceTimeModel→L[ℝ]ℝ := axisRead d
  have H := (M.Γ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (eAxis b) x)).clm_apply
    (hasFDerivAt_const (𝕜:=ℝ) (eAxis c) x)
  have Z := (P.hasFDerivAt.comp x H).fderiv
  have R := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (eAxis a)) Z
  simp at R
  have E : (fun y=>P (chartGamma G y (eAxis b) (eAxis c)))=(fun y=>christoffel G y d b c) :=
    funext (fun y=>actualGraph_christoffel_axes G y b c d)
  change fderiv ℝ (fun y=>P (chartGamma G y (eAxis b) (eAxis c))) x (eAxis a)=_ at R
  rw [E] at R
  exact R.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_written_linear_bound
#print axioms EMClassification.Tod4.actualGraph_written_bilinear_bound
#print axioms EMClassification.Tod4.actualGraph_christoffel_axes
#print axioms EMClassification.Tod4.actualGraph_christoffel_derivative_axes
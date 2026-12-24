import C30RSeatSpin.OriginalPhysicalTheSameTrueSignedLorentzGraphMakesItsOwnRegularMetricRoomAndPhysicalCopyWithoutAnySeparateSpatialGramR2

/-! The actual signed Gauss tensor is a positive scalar times the
same regular canonical sharp tensor. Use the sharp graph's own
normal and coframe, changing only the explicit scalar. The measured
signed Gram then gives the original chart and physical mirrored
copy without a second spacetime field of graph normals. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Matrix Tod4 SpinClifford ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

private theorem same_normal_scale_minkowski (r : ℝ) (u v : E) :
    graphMinkowskiPair (r • u) (r • v)=r^2*graphMinkowskiPair u v := by
  have q : (∑i:Ix3,(r*u i.succ)*(r*v i.succ))=
      r^2*(∑i:Ix3,u i.succ*v i.succ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [graphMinkowskiPair,PiLp.smul_apply,smul_eq_mul]
  rw [q]
  ring

private def same_normal_nonzero_scalar_change (r : ℝ) (rn : r≠0) : E≃L[ℝ]E :=
  let F : E→L[ℝ]E:=r • ContinuousLinearMap.id ℝ E
  let B : E→L[ℝ]E:=r⁻¹ • ContinuousLinearMap.id ℝ E
  { toLinearEquiv :=
      { F.toLinearMap with
        invFun := B
        left_inv := by
          intro v
          change r⁻¹ • (r • v)=v
          rw [smul_smul,inv_mul_cancel₀ rn,one_smul]
        right_inv := by
          intro v
          change r • (r⁻¹ • v)=v
          rw [smul_smul,mul_inv_cancel₀ rn,one_smul] }
    continuous_toFun := F.continuous
    continuous_invFun := B.continuous }

theorem the_same_actual_positive_even_Gauss_scale_uses_its_physical_sharp_graphs_existing_unit_normal_and_produces_the_original_signed_Spin_room
    {X:Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X SpaceModel) (ρ : X≃ₜ X)
    (keep : ∀x∈e.source,ρ x∈e.source)
    (coord : ∀x∈e.source,e (ρ x)=actualGraphFaceReflect (e x))
    (A G : Cov2) (c : E→ℝ) (w : SpaceModel→ℝ) (O : Set E)
    (gs : ∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)
    (ws : ContDiffOn ℝ ∞ w e.target)
    (n : SpaceModel→E) :
    let J:=actualStationaryGraphWrittenInclusion w
    MapsTo J e.target O →
    (∀z∈O,0<c z) →
    (∀z∈O,∀u v,chartB G z u v=c z*chartB A z u v) →
    (∀y∈e.target,actualGraphFaceMetricPull G (J y)=G (J y)) →
    (∀y∈e.target,w (actualGraphFaceReflect y)= -w y) →
    (∀y∈e.target,∃ D:E≃L[ℝ]E,
      ∀u v,chartB A (J y) u v=graphMinkowskiPair (D u) (D v)) →
    (∀y∈e.target,chartB A (J y) (n y) (n y)= -1 ∧
      ∀v,chartB A (J y) (n y) (fderiv ℝ J y v)=0) →
    ∃ W : ActualSpinMetricDoubleRoom X,
      W.chart=e ∧ W.gram=actualStationaryGraphWrittenMetric G w ∧
      (∀y∈e.target,∀i j,W.gram y i j=W.gram y j i) ∧
      (∀y∈e.target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (W.gram y) v) ∧
      (∀x∈W.chart.source,W.compatibleAt (W.copy ρ) x ∧
        (actualSpatialTransferMatrix (fderiv ℝ (W.chart∘ρ∘W.chart.symm) (W.chart x))).det= -1) := by
  intro J into cp read iso odd sharp normal
  let m := fun y=>(Real.sqrt (c (J y)))⁻¹ • n y
  have lor (y : SpaceModel) (hy:y∈e.target) :
      ∃ D:E≃L[ℝ]E,∀u v,chartB G (J y) u v=graphMinkowskiPair (D u) (D v) := by
    obtain ⟨L,frame⟩:=sharp y hy
    let r:=Real.sqrt (c (J y))
    have rp : 0<r := Real.sqrt_pos.mpr (cp (J y) (into hy))
    have rq : r^2=c (J y) := Real.sq_sqrt (cp (J y) (into hy)).le
    let D := L.trans (same_normal_nonzero_scalar_change r rp.ne')
    refine ⟨D,?_⟩
    intro u v
    calc
      _=c (J y)*chartB A (J y) u v := read (J y) (into hy) u v
      _=r^2*graphMinkowskiPair (L u) (L v) := by rw [frame,rq]
      _=graphMinkowskiPair (r • L u) (r • L v) := (same_normal_scale_minkowski r (L u) (L v)).symm
      _=_ := rfl
  have no (y : SpaceModel) (hy:y∈e.target) :
      chartB G (J y) (m y) (m y)= -1 ∧
        ∀v,chartB G (J y) (m y) (fderiv ℝ J y v)=0 := by
    let d:=Real.sqrt (c (J y))
    have C : 0<c (J y) := cp (J y) (into hy)
    have eq : c (J y)*(d⁻¹)^2=1 := by rw [inv_pow,Real.sq_sqrt C.le,mul_inv_cancel₀ C.ne']
    have readM : m y=d⁻¹ • n y := rfl
    constructor
    · rw [read (J y) (into hy),readM]
      simp only [map_smul,_root_.smul_apply,smul_eq_mul,(normal y hy).1]
      calc
        _=(c (J y)*(d⁻¹)^2)*(-1) := by ring
        _=_ := by rw [eq,one_mul]
    · intro v
      rw [read (J y) (into hy),readM]
      simp only [map_smul,_root_.smul_apply,smul_eq_mul,(normal y hy).2 v,mul_zero]
  obtain ⟨W,S,H,sy,po,co⟩:=
    the_actual_signed_finite_spacetime_graph_gives_its_own_smooth_positive_spatial_room_and_its_literal_physical_reflection
      e ρ keep coord G w O gs ws m into iso odd lor no
  exact ⟨W,S,H,H.symm ▸ sy,H.symm ▸ po,co⟩

#print axioms the_same_actual_positive_even_Gauss_scale_uses_its_physical_sharp_graphs_existing_unit_normal_and_produces_the_original_signed_Spin_room
end
end EMClassification.Tod3.SpinEnd

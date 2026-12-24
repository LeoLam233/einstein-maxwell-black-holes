import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_H_ONE_LIP_TIME_SMOOTH_R2
import TOD6_HORIZON_ACTUAL_CORNER_TRUE_SMOOTH_TRANSVERSE_LOCAL_EMBEDDING

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The true selected two-dimensional lip of the same original
closed horizons through p, with both exact ambient incidence
predicates and the original physical immersion. -/
theorem ClassificationInput.original_corner_one_actual_two_dimensional_lip
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hPlus : p ∈ H.HplusClosed) (hMinus : p ∈ H.HminusClosed) (hCl : p ∈ closure H.outside) :
    ∃ e : SpaceModel, ∃ _he : ‖e‖ = 1,
      let V := OriginalCornerTransversePlane e
      ∃ W : Set V, IsOpen W ∧ (0:V) ∈ W ∧
        ∃ X : V → SpaceTimeModel, X 0 = extChartAt STModel p p ∧
          MapsTo X W (extChartAt STModel p).target ∧
          ContDiffAt ℝ ∞ X 0 ∧ Injective (fderiv ℝ X 0) ∧ Module.finrank ℝ V = 2 ∧
          InjOn (fun y => (extChartAt STModel p).symm (X y)) W ∧
          ∀ y ∈ W, (extChartAt STModel p).symm (X y) ∈ H.HplusClosed ∩ H.HminusClosed := by
  obtain ⟨L,R,hR,d,hd,P,Q,hP0,hQ0,hChart,hRead,e,he,v,hv,top,hTop,a,ha0,ha,hu,hLip⟩ :=
    H.original_corner_one_actual_lip_and_time_smooth hPlus hMinus hCl
  let V := OriginalCornerTransversePlane e
  let z := extChartAt STModel p p
  let A : V →L[ℝ] SpaceModel := V.subtypeL
  let u := fun y : SpaceModel => P (a y • e+y)
  have hu₀ : u 0 = 0 := by simp only [u,ha0,zero_smul,add_zero,hP0]
  have hz : z+L (u 0,a 0 • e) ∈ (extChartAt STModel p).target := by
    rw [hu₀,ha0,zero_smul,←Prod.zero_eq_mk,map_zero,add_zero]
    exact (extChartAt STModel p).map_source (mem_extChartAt_source p)
  obtain ⟨W,hW,h0,hWX,hXS,hXI,hInj⟩ :=
    horizon_corner_actual_smooth_lip_restricts_to_true_transverse_embedding p z L e he a u ha hu hz
  let B := fun y : V => (u (A y),A y+a (A y) • e)
  let X := fun y : V => z+L (B y)
  have hZ : B 0 = 0 := by simp only [B,map_zero,ha0,hu₀,zero_smul,zero_add,Prod.zero_eq_mk]
  have hX0 : X 0 = z := by simp only [X,hZ,map_zero,add_zero]
  have haC : ContinuousAt a (A (0:V)) := by simpa using ha.continuousAt
  have huC : ContinuousAt u (A (0:V)) := by simpa using hu.continuousAt
  have hBC : ContinuousAt B (0:V) :=
    (huC.comp A.continuous.continuousAt).prodMk
      (A.continuous.continuousAt.add ((haC.comp A.continuous.continuousAt).smul continuousAt_const))
  let U := Ioo (-d) d ×ˢ ball (0:SpaceModel) R
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hU0 : B 0 ∈ U := by rw [hZ]; exact ⟨⟨neg_lt_zero.mpr hd,hd⟩,mem_ball_self hR⟩
  have hv0 : (A (0:V)) ∈ ball (0:SpaceModel) v := by rw [map_zero]; exact mem_ball_self hv
  have hWN : ∀ᶠ y : V in 𝓝 0, y ∈ W := hW.mem_nhds h0
  have hN := (hWN.and (hBC.tendsto.eventually (hU.mem_nhds hU0))).and
    (A.continuous.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hv0))
  obtain ⟨T,hT,hTo,h0T⟩ := _root_.mem_nhds_iff.mp hN
  refine ⟨e,he,T,hTo,h0T,X,hX0,fun y hy => hChart (hT hy).1.2,hXS,hXI,
    original_corner_true_transverse_plane_finrank e he,hInj.mono (fun y hy => (hT hy).1.1),?_⟩
  intro y hy
  have hG : (P-Q) (a (A y) • e+A y) = 0 := (hLip (A y) (ball_subset_closedBall (hT hy).2)).2.1
  have hpq : P (a (A y) • e+A y) = Q (a (A y) • e+A y) := sub_eq_zero.mp hG
  have hCoords : (B y).2 = a (A y) • e+A y := add_comm _ _
  have hP : (B y).1 = P (B y).2 := by rw [hCoords]
  have hQ : (B y).1 = Q (B y).2 := by rw [hCoords]; exact hpq
  exact ⟨(hRead (B y) (hT hy).1.2).2.1.mpr hP,(hRead (B y) (hT hy).1.2).2.2.mpr hQ⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_corner_one_actual_two_dimensional_lip

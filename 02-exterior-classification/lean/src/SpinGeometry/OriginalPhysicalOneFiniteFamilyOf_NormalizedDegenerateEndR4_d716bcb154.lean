
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedDegenerateOrbitProductGivesTheTrueScaledCartesianCylinderOnEveryActualAngularRoomR3
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Compact angular windows are chosen once, before the logarithmic cutting
height. The fixed ratio [e⁻¹,1] and those same windows cover every whole
closed unit slab of the original normalized degenerate end. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric MeasureTheory Tod4 RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ × ℝ)
local notation "PC" => 𝓘(ℝ,E)

variable {Q C : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold PC ∞ C] [CompactSpace C]

private theorem the_native_angular_chart_and_its_true_inverse_are_smooth (p : C) :
    ContMDiffOn PC PC ∞ (chartAt E p) (chartAt E p).source ∧
    ContMDiffOn PC PC ∞ (chartAt E p).symm (chartAt E p).target := by
  exact ⟨contMDiffOn_chart (I:=PC) (n:=∞) (x:=p),
    contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=p)⟩

theorem one_finite_family_of_native_angular_windows_covers_the_scaled_end_with_its_original_logarithm_on_every_entire_open_room
    (k : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ)
    (kt : k.target=Ioi b×ˢ(univ:Set C))
    (kf : ContMDiffOn CutModel (RModel.prod PC) ∞ k k.source)
    (ki : ContMDiffOn (RModel.prod PC) CutModel ∞ k.symm k.target) :
    ∃ (P : Finset C) (K : ↥P→Set E),
      (∀ i,IsCompact (K i) ∧ K i⊆(chartAt E i.val).target) ∧
      ∀s>b,∃ e : ↥P→OpenPartialHomeomorph Q SpaceModel,
        let W := fun i=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
        (∀i,(e i).source={q | q∈k.source ∧ (k q).2∈(chartAt E i.val).source} ∧
          ContMDiffOn CutModel CutModel ∞ (e i) (e i).source ∧
          ContMDiffOn CutModel CutModel ∞ (e i).symm (e i).target ∧
          IsCompact (W i) ∧ MeasurableSet (W i) ∧ W i⊆(e i).target ∧
          (∀y∈(e i).target,k ((e i).symm y)=(s-Real.log (y 0),(chartAt E i.val).symm (originalCylinderAxisCL y).2) ∧
            (k ((e i).symm y)).1= -Real.log (Real.exp (-s)*y 0)) ∧
          ∀y∈W i,(restMassInnerAxialProductEquiv y).2∈K i ∧ Real.exp (-1)≤y 0 ∧ y 0≤1 ∧
            k ((e i).symm y)=(s-Real.log (y 0),(chartAt E i.val).symm (originalCylinderAxisCL y).2) ∧
            (k ((e i).symm y)).1= -Real.log (Real.exp (-s)*y 0)) ∧
        (∀q∈k.source,(k q).1∈Icc s (s+1)→∃i,q∈(e i).source ∧ e i q∈W i) := by
  classical
  let χ : C→OpenPartialHomeomorph C E := chartAt E
  have cent (p : C) : p∈(χ p).source := mem_chart_source _ _
  choose δ dp win using (fun p : C=>
    Metric.isOpen_iff.mp (χ p).open_target (χ p p) ((χ p).map_source (cent p)))
  let V : C→Set C := fun p=>(χ p).source∩(χ p) ⁻¹' ball (χ p p) (δ p/2)
  have vo (p : C) : IsOpen (V p) :=
    (χ p).continuousOn.isOpen_inter_preimage (χ p).open_source isOpen_ball
  have vc : (univ:Set C)⊆⋃p,V p := by
    intro p _
    exact mem_iUnion.mpr ⟨p,cent p,mem_ball_self (half_pos (dp p))⟩
  obtain ⟨P,cover⟩ := isCompact_univ.elim_finite_subcover V vo vc
  let K : ↥P→Set E := fun i=>closedBall (χ i.val i.val) (δ i.val/2)
  have compact (i : ↥P) : IsCompact (K i) := isCompact_closedBall _ _
  have inTarget (i : ↥P) : K i⊆(χ i.val).target := by
    intro z hz
    exact win i.val (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self (dp i.val))))
  refine ⟨P,K,fun i=>⟨compact i,inTarget i⟩,?_⟩
  intro s hs
  choose e eS eT ef ei write read unit using (fun i : ↥P =>
    the_same_original_normalized_degenerate_log_product_has_a_genuine_scaled_three_dimensional_chart_in_each_of_its_own_angular_rooms
      k (χ i.val) b s kt kf ki (the_native_angular_chart_and_its_true_inverse_are_smooth i.val).1
      (the_native_angular_chart_and_its_true_inverse_are_smooth i.val).2)
  let L := originalCylinderAxisCL
  let V₀ := fun i=>Icc (Real.exp (-1)) 1×ˢK i
  let W := fun i=>L ⁻¹' V₀ i
  have Wtarget (i : ↥P) : W i⊆(e i).target := by
    intro y hy
    rw [eT i]
    change L y∈Ioo 0 (Real.exp (s-b))×ˢ(χ i.val).target
    refine ⟨⟨(Real.exp_pos (-1)).trans_le hy.1.1,hy.1.2.trans_lt ?_⟩,inTarget i hy.2⟩
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (sub_pos.mpr hs)
  have wc (i : ↥P) : IsCompact (W i) := by
    have J : (L.symm : ℝ×E→SpaceModel) '' (V₀ i)=W i := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        change L (L.symm y)∈V₀ i
        rwa [L.apply_symm_apply]
      · intro hz
        exact ⟨L z,hz,L.symm_apply_apply z⟩
    rw [←J]
    exact (isCompact_Icc.prod (compact i)).image L.symm.continuous
  have Lmeasure := the_actual_cylinder_columns_are_the_same_as_the_original_measured_radial_and_angular_axes.1
  refine ⟨e,?_⟩
  change (∀i,_ ∧ _ ∧ _ ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧ W i⊆(e i).target ∧ _ ∧ _) ∧ _
  constructor
  · intro i
    refine ⟨eS i,ef i,ei i,wc i,(wc i).isClosed.measurableSet,Wtarget i,read i,?_⟩
    intro y hy
    have R := read i y (Wtarget i hy)
    have hyK : (L y).2∈K i := hy.2
    rw [show (L:SpaceModel→ℝ×E)=restMassInnerAxialProductEquiv from Lmeasure] at hyK
    exact ⟨hyK,hy.1.1,hy.1.2,R.1,R.2⟩
  · intro q hq hS
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cover (mem_univ (k q).2))
    obtain ⟨hP,hV⟩ := mem_iUnion.mp hp
    let i : ↥P := ⟨p,hP⟩
    have ke : q∈(e i).source := by
      rw [eS i]
      exact ⟨hq,hV.1⟩
    refine ⟨i,ke,?_⟩
    change L (e i q)∈V₀ i
    refine ⟨(unit i q ke).mp hS,?_⟩
    rw [write i q ke]
    exact ball_subset_closedBall hV.2
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.one_finite_family_of_native_angular_windows_covers_the_scaled_end_with_its_original_logarithm_on_every_entire_open_room

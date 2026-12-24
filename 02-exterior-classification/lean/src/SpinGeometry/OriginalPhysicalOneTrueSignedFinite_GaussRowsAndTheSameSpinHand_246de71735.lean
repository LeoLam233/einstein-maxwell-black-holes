import C30RSeatSpin.OriginalPhysicalTheSameMeasuredSpinCoframeFixesTheActualInwardCyclicHandAcrossTheFiniteComparisonChartR2
import C30RSeatSpin.OriginalPhysicalInwardFieldsNeedOnlyTheirLiteralAtPointReadingInTheSameSignedRoomR3
import TOD2_FORWARD_KN_ACTUAL_RAISING_THE_ORIGINAL_STATIONARY_COVECTOR_AND_CONTRACTING_THE_REAL_HORIZONTAL_CURVATURE_ON_THE_SAME_SECTION_GIVES_ONE_IN_H3A111CA9C7_M98

/-! Use only the genuine centered positive readings of the fixed Gauss
book. The same Spin coframe fixes the receiving hand of the cyclic
electric component; the same spatial transition raises both indices
of the curvature current. Thus one obtains the inward field seed on
the actual signed room, without another field given in an overlap. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Matrix Tod4 SpinClifford RestHarmonic ChartCovariance PairedGeometry SwitchedFlux Recovery
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

set_option maxRecDepth 6500 in
theorem the_same_actual_finite_comparison_room_builds_its_smooth_native_inward_currents_from_the_original_centered_Gauss_rows_and_the_same_measured_spin_hand
    (U : Set M) (uo : IsOpen U) [Nonempty U]
    (t : M→ℝ) (E Z : RestActualSpatialDivergenceField (A.restrictOpen U uo))
    (F : ActualC30RMarkedSpinLift A) (hand : M→ℝ)
    (unit : ∀p,hand p=1 ∨ hand p= -1)
    (mark : ∀p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p y))
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (p : M) (W : Set SpaceModel) (wo : IsOpen W) (wp : A.chart p p∈W) (wt : W⊆(A.chart p).target)
    (T₀ : SpaceModel→ℝ) (ts : ContDiffOn ℝ ∞ T₀ W)
    (B Ω : SpatialCov2) (b : SpaceModel→Tangent)
    (bs : ∀i j,ContDiffOn ℝ ∞ (fun y=>B y i j) W)
    (os : ∀i j,ContDiffOn ℝ ∞ (fun y=>Ω y i j) W)
    (ss : ∀i,ContDiffOn ℝ ∞ (fun y=>b y i) W)
    (alt : ∀y∈W,∀i j,B y i j= -B y j i) :
    let C := A.restrictOpen U uo
    let h := A.metric p
    let el := fun y i=>hand p*restActualSpatialCyclicDensity (B y) i/actualHorizontalChartDensity h y
    let zl := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ ((h y)⁻¹ *ᵥ b y))
    (∀q : U,q.val∈(A.chart p).source→A.chart p q.val∈W→
      let a := A.chart q.val q.val
      let c := A.chart p q.val
      let L := actualSpatialJacobian (A.transition q.val p) a
      let k := C.metric q a
      T₀ c=t q.val ∧
      (∀i,E.vector q a i=hand q.val*restActualSpatialCyclicDensity (L.transpose*B c*L) i/
        actualHorizontalChartDensity (C.metric q) a) ∧
      (Z.vector q a).ofLp=k⁻¹ *ᵥ ((L.transpose*Ω c*L) *ᵥ (k⁻¹ *ᵥ (L.transpose *ᵥ b c)))) →
    ∃ seed : ActualFixedOriginalPhysicalInwardRoomSeed A U uo t E Z p,
      seed.W=W ∧ seed.t₀=T₀ ∧ seed.E₀=el ∧ seed.Z₀=zl := by
  intro C h el zl original
  have hp (y : SpaceModel) (hy : y∈W) : 0<(h y).det := A.metricPositive p y (wt hy)
  have hd : ContDiffOn ℝ ∞ (actualHorizontalChartDensity h) W :=
    (actualMatrix_det_contDiffOn W h (fun i j=>(A.metricSmooth p i j).mono wt)).sqrt
      (fun y hy=>(hp y hy).ne')
  have es (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>el y i) W := by
    change ContDiffOn ℝ ∞ (fun y=>hand p*B y (actualSpatialNext i) (actualSpatialPrev i)/
      actualHorizontalChartDensity h y) W
    exact (contDiffOn_const.mul (bs _ _)).div hd (fun y hy=>(Real.sqrt_pos.mpr (hp y hy)).ne')
  have invs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>(h y)⁻¹ i j) W :=
    actualMatrix_inverse_coefficient_contDiffOn W h (fun i j=>(A.metricSmooth p i j).mono wt)
      (fun y hy=>(hp y hy).ne') i j
  have zs (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>zl y i) W := by
    change ContDiffOn ℝ ∞ (fun y=>∑j:Ix3,(h y)⁻¹ i j*
      (∑k:Ix3,Ω y j k*(∑l:Ix3,(h y)⁻¹ k l*b y l))) W
    exact ContDiffOn.sum (fun j _=>(invs i j).mul
      (ContDiffOn.sum (fun k _=>(os j k).mul (ContDiffOn.sum (fun l _=>(invs k l).mul (ss l))))))
  refine the_same_smooth_inward_room_is_registered_in_all_physical_charts_by_its_centred_read_of_each_original_point
    U uo t E Z p W wo wp wt T₀ el zl ts es zs ?_
  intro q qp qw
  let a := A.chart q.val q.val
  let c := A.chart p q.val
  let L := actualSpatialJacobian (A.transition q.val p) a
  let k := C.metric q a
  have qs : q.val∈(A.chart q.val).source := A.memSource q.val
  have G : k=L.transpose*h c*L := by
    have g := A.metricTransition q.val p q.val ⟨qs,qp⟩
    change k=L.transpose*h (A.transition q.val p a)*L at g
    rwa [A.transition_reads qs] at g
  obtain ⟨lu,_⟩ := the_same_measured_spin_coframes_fix_the_actual_chart_determinant_hand_for_the_inward_cyclic_current
    F hand unit mark sym pos q.val p q.val qs qp
  have hu : IsUnit (h c).det := isUnit_iff_ne_zero.mpr (hp c qw).ne'
  obtain ⟨tread,eread,zread⟩ := original q qp qw
  refine ⟨tread,?_,?_⟩
  · let ef := fun i : Ix3=>hand q.val*restActualSpatialCyclicDensity (L.transpose*B c*L) i/
      Real.sqrt (A.metric q.val a).det
    have eEq : (E.vector q a).ofLp=ef := funext eread
    change L *ᵥ (E.vector q a).ofLp=_
    rw [eEq]
    exact the_same_measured_spin_transition_carries_the_original_electric_cyclic_reader_with_the_receiving_coframe_hand
      F hand unit mark sym pos q.val p q.val qs qp (B c) (alt c qw)
  · let v := k⁻¹ *ᵥ (L.transpose *ᵥ b c)
    have raised : L *ᵥ v=(h c)⁻¹ *ᵥ b c :=
      rest_mass_spatial_raising_same_Gram_recharts (h c) k L hu lu G (b c)
    have cov : (L.transpose*Ω c*L) *ᵥ v=L.transpose *ᵥ (Ω c *ᵥ ((h c)⁻¹ *ᵥ b c)) := by
      rw [←raised]
      simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
    change L *ᵥ (Z.vector q a).ofLp=_
    rw [zread]
    change L *ᵥ (k⁻¹ *ᵥ ((L.transpose*Ω c*L) *ᵥ v))=_
    rw [cov]
    exact rest_mass_spatial_raising_same_Gram_recharts (h c) k L hu lu G
      (Ω c *ᵥ ((h c)⁻¹ *ᵥ b c))

#print axioms the_same_actual_finite_comparison_room_builds_its_smooth_native_inward_currents_from_the_original_centered_Gauss_rows_and_the_same_measured_spin_hand
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin

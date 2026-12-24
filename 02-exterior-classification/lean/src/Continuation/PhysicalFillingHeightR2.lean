import C30RLead14OriginalCoreTransportR2
import C30RLead14FiniteBandPathBookR4
import C30RLead14TrueOuterJoinLineR3

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [TopologicalSpace B] [ChartedSpace SpaceModel B]

/-- The genuine stationary read of the unchanged old part in one
actual copy. This condition is about the original metric and charts,
not existence of paths or estimates for maximal graphs. -/
structure C30RLead14RetainedPhysicalCopy
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel)
    (a b : ℝ) (L : Set M) (K : Set H.outside)
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (ref : B) where
  τ : M→ℝ
  q : M→B
  τC : ContinuousOn τ L
  qC : ContinuousOn q L
  τD : ∀ x∈L,MDifferentiableAt STModel RModel τ x
  qD : ∀ x∈L,MDifferentiableAt STModel CutModel q x
  physical : ∀ x∈L,∀ v : TVec x,FutureTimelike H.g H.timeDirection x v→
    let p := (actualStationaryRealTangent (mfderiv STModel RModel τ x v),mfderiv STModel CutModel q x v)
    0<p.1∧filledADMShiftPair (A (q x)) (h (q x)) (Z (q x)) 1 p p<0
  sameZero : ∀ x∈K,τ x.val=0
  ref₀ : q (H.flow.eval a (H.selectedEnd.ι z))=ref
  ref₁ : q (H.flow.eval b (H.selectedEnd.ι z))=ref
  wait : filledADMShiftPair (A ref) (h ref) (Z ref) 1 (1,0) (1,0)<0

structure C30RLead14PhysicalOuterJoinLine (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B)
    (Z : (x : B)→ActualFillingWrittenVector x) (x₀ x₁ : B) where
  f : ℝ→B
  room : Opens ℝ
  carrier : Icc (0:ℝ) 1⊆room
  smooth : ContMDiffOn RModel CutModel 1 f room
  first : f 0=x₀
  last : f 1=x₁
  hclock : ContinuousOn (fun r=>filledADMShiftPair (A (f r)) (h (f r)) (Z (f r)) 1 (1,0) (1,0)) (Icc (0:ℝ) 1)
  timelike : ∀ r∈Icc (0:ℝ) 1,filledADMShiftPair (A (f r)) (h (f r)) (Z (f r)) 1 (1,0) (1,0)<0
  cross : ContinuousOn (fun r=>
    let W : SpaceModel := mfderiv RModel CutModel f r (show ℝ from 1)
    h (f r) (Z (f r)) W+h (f r) W (Z (f r))) (Icc (0:ℝ) 1)
  radial : ContinuousOn (fun r=>
    let W : SpaceModel := mfderiv RModel CutModel f r (show ℝ from 1)
    h (f r) W W) (Icc (0:ℝ) 1)

set_option maxHeartbeats 0 in
/-- The same original compact core controls the eventual genuine
filling. Once its own two physical copies, an actual outer bridge
line, and the finite attached bands have been made, the closed
maximal-graph homotopy has a height bound originating in H and
these explicit metric slots. It does not take two-way paths. -/
theorem c30rLead14_original_core_and_one_physical_closed_double_pay_their_entire_height_bound
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (hz : H.R<‖z‖)
    (K : Set H.outside) (KC : IsCompact K) {ι : Type*} [Fintype ι] (Y : ι→Type*) :
    ∃ (a b : ℝ) (L : Set M),IsCompact L∧L⊆H.outside ∧
      ∀ (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
        (x₀ x₁ : B)
        (P₀ : C30RLead14RetainedPhysicalCopy H z a b L K A h Z x₀)
        (P₁ : C30RLead14RetainedPhysicalCopy H z a b L K A h Z x₁)
        (outer : C30RLead14PhysicalOuterJoinLine A h Z x₀ x₁)
        (Bands : ∀ i,C30RLead14FilledPhysicalBand A h Z (Y i)),
      let J := ((fun q : H.outside=>P₀.q q.val) '' K)∪((fun q : H.outside=>P₁.q q.val) '' K)
      (∀ (i : ι) (p : Y i) (θ : ℝ),(Bands i).point p (θ,0)∈J) →
      (∀ y,y∈J ∨ ∃ (i : ι) (p : Y i) (θ r : ℝ),r∈Icc (0:ℝ) 1 ∧ (Bands i).point p (θ,r)=y) →
      ∀ S≥0,(∀ x,0<A x)→(∀ x w,0≤h x w w)→(∀ x,h x (Z x) (Z x)≤S^2*(A x)^2) →
      ∃ C≥0,∀ s∈Icc (0:ℝ) 1,∀ u : B→ℝ,
        ContMDiff CutModel RModel 1 u→u x₀=0→
        (∀ (x : B) (t : ℝ) (v : ActualFillingWrittenVector x),0<t→
          filledADMShiftPair (A x) (h x) (Z x) s (t,v) (t,v)<0→
          0<t-actualStationaryRealTangent (mfderiv CutModel RModel u x v)) →
        ∀ x,|u x|≤8*(1+S)*C := by
  obtain ⟨a,b,L,LC,LU,orig⟩ :=
    c30rLead14_original_input_chooses_the_retained_copy_core_path_tube (B:=B) H z hz K KC
  refine ⟨a,b,L,LC,LU,?_⟩
  intro A h Z x₀ x₁ P₀ P₁ outer Bands J attached cover S S0 AP HP ZP
  obtain ⟨C₀,p₀,core₀⟩ := orig A h Z P₀.τ P₀.q x₀ P₀.τC P₀.qC P₀.τD P₀.qD
    P₀.physical P₀.sameZero P₀.ref₀ P₀.ref₁ P₀.wait
  obtain ⟨C₁,p₁,core₁⟩ := orig A h Z P₁.τ P₁.q x₁ P₁.τC P₁.qC P₁.τD P₁.qD
    P₁.physical P₁.sameZero P₁.ref₀ P₁.ref₁ P₁.wait
  let C := max C₀ C₁
  have C0 : 0≤C := p₀.trans (le_max_left _ _)
  have bound₀ := c30rLead14_actual_reference_wait_extends_the_same_physical_path_book A h Z x₀
    ((fun q : H.outside=>P₀.q q.val) '' K) C₀ C (le_max_left _ _) P₀.wait core₀
  have bound₁ := c30rLead14_actual_reference_wait_extends_the_same_physical_path_book A h Z x₁
    ((fun q : H.outside=>P₁.q q.val) '' K) C₁ C (le_max_right _ _) P₁.wait core₁
  obtain ⟨k,k0,enter,leave⟩ :=
    c30rLead14_one_true_signed_outer_join_line_pays_both_cross_copy_paths A h Z outer.f outer.room
      outer.room.isOpen outer.carrier outer.smooth outer.hclock outer.timelike outer.cross outer.radial
  rw [outer.first,outer.last] at enter leave
  obtain ⟨D,D0,book⟩ := c30rLead14_actual_finite_material_collar_cover_pays_the_whole_outer_path_book
    A h Z J Y Bands attached cover
  let T := C+k+D
  have T0 : 0≤T := by dsimp only [T]; positivity
  refine ⟨T,T0,?_⟩
  have out := c30rLead14_same_closed_filling_core_join_and_real_radial_pieces_pay_height A h Z
    x₀ x₁ _ _ C k D S k0.le D0 S0 P₀.wait bound₀ bound₁ (.single enter) (.single leave) book AP HP ZP
  intro s I u US u0 U x
  have eq : 4*(1+S)*(|-T|+|T|)=8*(1+S)*T := by rw [abs_neg,abs_of_nonneg T0]; ring
  rw [←eq]
  exact out s I u US u0 U x

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_original_core_and_one_physical_closed_double_pay_their_entire_height_bound

import integration_tod3.SpinActualTheChosenCrossingAutomaticallyHasAllAmbientSpinComparisonsFromOneTrueSphericalInwardHalfR4
import integration_tod3.SpinActualTheTwoPhysicalHalfLiftsGlueThroughTheirOneReferenceOnEachDisjointRealCompactCollar

/-!
Make the comparison record from the two actual ordinary ambient spin
books and the two sides of each genuine chosen crossing. The
reference coframe is not another free field: it is the marked
Cholesky coframe of the actual doubled metric in that crossing.
All subsequent Dirac jets use this same spin structure.
-/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Matrix Tod4 SpinObstruction
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M I : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_two_exact_physical_halves_and_their_true_crossing_references_glue_their_entire_spin_bundle_on_the_same_double
    (U : Bool→Set M) (disjoint : Disjoint (U false) (U true))
    (H : ∀ b,ActualSpinOrdinaryAmbientHalf A (U b))
    (o : I→M) (room : M→Bool⊕I)
    (ordinary : ∀ p b,room p=.inl b↔p∈U b)
    (belongs : ∀ p b,p∈U b→(A.chart p).source⊆U b)
    (crossing : ∀ p i,room p=.inr i→A.chart p=A.chart (o i) ∧ A.metric p=A.metric (o i))
    (separate : Pairwise fun i j=>Disjoint (A.chart (o i)).source (A.chart (o j)).source)
    (s : I→ℝ) (sign : ∀ i,s i*s i=1)
    (sym : ∀ i y,y∈(A.chart (o i)).target→∀ a b,A.metric (o i) y a b=A.metric (o i) y b a)
    (pos : ∀ i y,y∈(A.chart (o i)).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric (o i) y) v)
    (ref : ∀ i b,ActualSpinOneFixedAmbientCollarReference A (H b) (o i) (s i)) :
    ∃ F : ActualC30RMarkedSpinLift A,
      (∀ p b,room p=.inl b→F.coframe p=(H b).coframe p) ∧
      (∀ p i,room p=.inr i→F.coframe p=(fun y=>actualPhysicalOrientedSpinCoframe (s i) (A.metric p y))) ∧
      (∀ p q x b,room p=.inl b→ room q=.inl b→F.lift p q x=(H b).lift p q x) := by
  let K (i : I) (y : SpaceModel) := actualPhysicalOrientedSpinCoframe (s i) (A.metric (o i) y)
  let P (p : M) : SpaceModel→SpinRealMatrix := match room p with
    | .inl b => (H b).coframe p
    | .inr i => K i
  let Q (i : I) (p x : M) : NativeSpinQuaternion := match room p with
    | .inl b => (ref i b).ref p x
    | .inr _ => actualSpinQOne
  have PA (p : M) (b : Bool) (h : room p=.inl b) : P p=(H b).coframe p := by simp only [P,h]
  have PC (p : M) (i : I) (h : room p=.inr i) : P p=K i := by simp only [P,h]
  have QR (i : I) (p x : M) (b : Bool) (h : room p=.inl b) : Q i p x=(ref i b).ref p x := by
    simp only [Q,h]
  have gK (i : I) (y : SpaceModel) (hy : y∈(A.chart (o i)).target) :
      (K i y).transpose*K i y=A.metric (o i) y :=
    (actual_same_metric_oriented_frame_pair (s i) (sign i) (A.metric (o i) y) (sym i y hy) (pos i y hy)).2.2.1
  have sK (i : I) (a b : Ix3) :
      ContDiffOn ℝ ∞ (fun y=>K i y a b) (A.chart (o i)).target := by
    let V : TopologicalSpace.Opens SpaceModel := ⟨(A.chart (o i)).target,(A.chart (o i)).open_target⟩
    exact actual_native_spin_matrix_product_smooth V (fun _=>actualSpinFrameOrientation (s i))
      (fun y=>actualSpinCoframe (A.metric (o i) y)) (fun _ _=>contDiffOn_const)
      (actual_native_spin_frames_smooth (A.chart (o i)).target (A.metric (o i)) (A.metricSmooth (o i)) (sym i) (pos i)).1 a b
  let D : ActualSpinDoubleMarkedComparisons A I := {
    room := room
    side := U
    disjointSides := disjoint
    sideSource := fun p b h=>belongs p b ((ordinary p b).mp h)
    chart := fun i=>A.chart (o i)
    disjointCollars := separate
    chartRead := fun p i h=>(crossing p i h).1
    coframe := P
    coframeMetric := by
      intro p y hy
      cases h : room p with
      | inl b =>
        rw [PA p b h]
        exact (H b).gram p ((ordinary p b).mp h) y hy
      | inr i =>
        obtain ⟨c,m⟩ := crossing p i h
        rw [c] at hy
        rw [PC p i h,m]
        exact gK i y hy
    coframeSmooth := by
      intro p a b
      cases h : room p with
      | inl k =>
        rw [PA p k h]
        exact (H k).smoothFrame p ((ordinary p k).mp h) a b
      | inr i =>
        rw [PC p i h,(crossing p i h).1]
        exact sK i a b
    collarCoframe := K
    coframeRead := PC
    half := fun b=>(H b).lift
    halfUnit := fun b p q x a c xp xq=>(H b).unit p q x ((ordinary p b).mp a) ((ordinary q b).mp c) xp xq
    halfId := fun b p x a xp=>(H b).identity p x ((ordinary p b).mp a) xp
    halfCycle := fun b p q r x a c d xp xq xr=>(H b).cocycle p q r x
      ((ordinary p b).mp a) ((ordinary q b).mp c) ((ordinary r b).mp d) xp xq xr
    halfPhysical := by
      intro b p q x a c xp xq
      rw [PA p b a,PA q b c]
      exact (H b).physical p q x ((ordinary p b).mp a) ((ordinary q b).mp c) xp xq
    halfSmooth := fun b p q a c=>(H b).smoothLift p q ((ordinary p b).mp a) ((ordinary q b).mp c)
    reference := Q
    referenceUnit := by
      intro i p b x a xo xp
      rw [QR i p x b a]
      exact (ref i b).unit p x ((ordinary p b).mp a) xo xp
    referenceLaw := by
      intro i b p q x a c xo xp xq
      rw [QR i p x b a,QR i q x b c]
      exact (ref i b).compatible p q x ((ordinary p b).mp a) ((ordinary q b).mp c) xo xp xq
    referencePhysical := by
      intro i p b x a xo xp
      dsimp only
      rw [PA p b a,QR i p x b a]
      exact (ref i b).physical p x ((ordinary p b).mp a) xo xp
    referenceSmooth := by
      intro i p b a
      simpa only [Q,a,ActualSpatialMetricAtlas.spinOverlap,actualSpinAnnularChartOverlap] using
        (ref i b).smooth p ((ordinary p b).mp a) }
  let F := D.actualSamePhysicalSpinLiftOnTheConstructedDouble
  refine ⟨F,?_,?_,?_⟩
  · intro p b h
    exact PA p b h
  · intro p i h
    change P p=(fun y=>actualPhysicalOrientedSpinCoframe (s i) (A.metric p y))
    simp only [PC p i h,(crossing p i h).2,K]
  · intro p q x b h k
    change D.wholeLift p q x=(H b).lift p q x
    simp only [ActualSpinDoubleMarkedComparisons.wholeLift,D,h,k,ite_eq_left rfl,ite_eq_left True.intro]

#print axioms actual_spin_two_exact_physical_halves_and_their_true_crossing_references_glue_their_entire_spin_bundle_on_the_same_double
end
end EMClassification.Tod3.SpinClifford

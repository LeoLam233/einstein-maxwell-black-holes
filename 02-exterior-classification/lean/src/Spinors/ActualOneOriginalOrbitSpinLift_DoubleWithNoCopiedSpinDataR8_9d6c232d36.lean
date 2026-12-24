import integration_tod3.SpinActualTheSameLiteralOriginalSpinLiftAndPhysicalAnnularReflectionPayOneHandednessAcrossBothGenuineSidesR5
import integration_tod3.SpinActualTwoGenuineOrdinarySpinHalvesAndTheirOwnPhysicalSphericalCrossingsGlueTheWholeDoubleR4

/-!
The physical double requires just one ordinary spin structure on the
original orbit section. Its genuine copy supplies the second half.
The true spherical collars determine their common handedness and
their ambient comparison sections. In particular the caller supplies
no reference spinor, negative half spin lift, relative sign or
quaternion cocycle at any crossing.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford SpinObstruction
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M N I : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : ActualSpatialMetricAtlas M}

def actualSpinTheOneHomeomorphRestrictsToItsOwnTwoSphericalInwardRooms
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X≃ₜ Y) (P : Set X) (Q : Set Y) (mark : ∀ x,x∈P↔f x∈Q) :
    P≃ₜ Q where
  toFun:=fun x=>⟨f x.val,(mark x.val).mp x.property⟩
  invFun:=fun y=>⟨f.symm y.val,(mark _).mpr ((f.apply_symm_apply y.val).symm ▸ y.property)⟩
  left_inv:=fun x=>Subtype.ext (f.symm_apply_apply x.val)
  right_inv:=fun y=>Subtype.ext (f.apply_symm_apply y.val)
  continuous_toFun:=(f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(f.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem actual_spin_one_literal_original_orbit_lift_and_its_genuine_spherical_crossings_supply_the_entire_doubled_spin_bundle_with_its_own_true_seam_coframes
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (F : ActualC30RMarkedSpinLift C) (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x) (sep : ∀ x∈U,ρ x∉U)
    (posChart : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (posMetric : ∀ p : U,A.metric p.val=C.metric (e p))
    (negChart : ∀ p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U Uo e C p))
    (negMetric : ∀ p : U,A.metric (ρ p.val)=C.metric (e p))
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (o : I→M)
    (cover : ∀ x,x∉U→ρ x∉U→∃ i,x∈(A.chart (o i)).source)
    (written : ∀ i x,x∉U→ρ x∉U→x∈(A.chart (o i)).source→
      A.chart x=A.chart (o i) ∧ A.metric x=A.metric (o i))
    (disj : Pairwise (fun i j=>Disjoint (A.chart (o i)).source (A.chart (o j)).source))
    (keep : ∀ i x,x∈(A.chart (o i)).source→ρ x∈(A.chart (o i)).source)
    (nz : ∀ i x,x∈(A.chart (o i)).source→A.chart (o i) x≠0)
    (ret : ∀ i x,x∈(A.chart (o i)).source→
      A.chart (o i) (ρ x)=((‖A.chart (o i) x‖^2)⁻¹:ℝ) • A.chart (o i) x)
    (sym : ∀ i y,y∈(A.chart (o i)).target→∀ a b,A.metric (o i) y a b=A.metric (o i) y b a)
    (pos : ∀ i y,y∈(A.chart (o i)).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric (o i) y) v)
    (J : I→Set ℝ) (jc : ∀ i,Convex ℝ (J i)) :
    let positiveBand:=fun i=>(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A (o i)).source
    (∀i,(positiveBand i)≃ₜ ((J i)×ActualEndUnitSphere)) →
    (∀i,Nonempty (positiveBand i)) →
    ∃ (W : ActualC30RMarkedSpinLift A) (seamSign : I→ℝ),
      (∀ i,seamSign i=1 ∨ seamSign i= -1) ∧
      (∀ p : U,W.coframe p.val=F.coframe (e p)) ∧
      (∀ p q x : U,W.lift p.val q.val x.val=F.lift (e p) (e q) (e x)) ∧
      (∀ p : U,∀y,W.coframe (ρ p.val) y= -F.coframe (e p) y) ∧
      (∀ p q x : U,W.lift (ρ p.val) (ρ q.val) (ρ x.val)=F.lift (e p) (e q) (e x)) ∧
      ∀ x,x∉U→ρ x∉U→∃i,x∈(A.chart (o i)).source ∧
        ∀y,W.coframe x y=actualPhysicalOrientedSpinCoframe (seamSign i) (A.metric x y) := by
  classical
  intro positiveBand bands bases
  let V:=ρ ⁻¹' U
  let Vo:=Uo.preimage ρ.continuous
  let r:=actualSpinTheTrueCopiedHalfHomeomorph U ρ
  let _ : Nonempty V := ⟨r.symm (Classical.choice inferInstance)⟩
  let negativeBand:=fun i=>(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Vo A (o i)).source
  have copy (p : U) : A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (A.chart p.val) := by
    rw [posChart p]
    exact negChart p
  have inside (p : M) (pu : p∈U) : (A.chart p).source⊆U := by
    intro x hx
    rw [posChart (⟨p,pu⟩ : U)] at hx
    change x∈(ActualSpatialMetricAtlas.restrictOpenInclusion U Uo).target ∩ _ at hx
    have z := hx.1
    rwa [ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo] at z
  have otherInside (p : M) (pv : p∈V) : (A.chart p).source⊆V := by
    let a : U := ⟨ρ p,pv⟩
    have aChart : A.chart p=ρ.toOpenPartialHomeomorph.trans (A.chart a.val) :=
      (congrArg A.chart (inv p)).symm.trans (copy a)
    intro x hx
    rw [aChart,OpenPartialHomeomorph.trans_source] at hx
    exact inside a.val a.property hx.2
  obtain ⟨G,K,gf,kf,gl,kl⟩ :=
    actual_spin_the_genuine_original_and_copied_half_charts_automatically_register_both_physical_spin_lifts_with_one_original_set_of_quaternions
      Uo A e C F ρ inv posChart posMetric negChart negMetric
  have kg (p : V) (y : SpaceModel) : K.coframe p y= -G.coframe (r p) y := by
    exact (kf p y).trans (congrArg (fun m : SpinRealMatrix=> -m) (gf (r p) y).symm)
  obtain ⟨H,hCo,hLift⟩ :=
    actual_spin_the_true_open_half_lift_returns_all_ordinary_doubled_chart_rows_without_changing_any_restricted_spin_data Uo G inside
  obtain ⟨L,lCo,lLift⟩ :=
    actual_spin_the_true_open_half_lift_returns_all_ordinary_doubled_chart_rows_without_changing_any_restricted_spin_data Vo K otherInside
  have align (i : I) (x : V) : x∈negativeBand i↔r x∈positiveBand i := by
    change x∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Vo A (o i)).source ↔
      r x∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A (o i)).source
    rw [A.actualSpinInwardCrossing_source Vo (o i),A.actualSpinInwardCrossing_source Uo (o i)]
    change x.val∈(A.chart (o i)).source↔ρ x.val∈(A.chart (o i)).source
    exact ⟨keep i _,fun h=>inv x.val ▸ keep i _ h⟩
  have refs (i : I) :
      ∃ s : ℝ,s*s=1 ∧ Nonempty (ActualSpinOneFixedAmbientCollarReference A H (o i) s) ∧
        Nonempty (ActualSpinOneFixedAmbientCollarReference A L (o i) s) := by
    let b : positiveBand i := Classical.choice (bases i)
    let j:=actualSpinTheOneHomeomorphRestrictsToItsOwnTwoSphericalInwardRooms r (negativeBand i) (positiveBand i) (align i)
    let _ : PreconnectedSpace (J i) := isPreconnected_iff_preconnectedSpace.mp (jc i).isPreconnected
    have dim : 1<Module.rank ℝ SpaceModel := by
      have f : Module.finrank ℝ SpaceModel=3 := by simp [SpaceModel]
      rw [←Module.finrank_eq_rank,f]
      norm_num
    let _ : PreconnectedSpace ActualEndUnitSphere :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere dim (0:SpaceModel) 1)
    have pc : IsPreconnected (positiveBand i) := by
      apply isPreconnected_iff_preconnectedSpace.mpr
      constructor
      have rB : (bands i).symm '' (univ : Set ((J i)×ActualEndUnitSphere))=univ := by
        rw [Set.image_univ,(bands i).symm.surjective.range_eq]
      rw [←rB]
      exact isPreconnected_univ.image (bands i).symm (bands i).symm.continuous.continuousOn
    obtain ⟨s,ss,pa,pb⟩ := actual_spin_one_true_crossing_with_its_actual_annular_reflection_and_one_original_spin_lift_has_the_same_handedness_in_both_physical_half_lifts
      Uo ρ inv copy sm (o i) (keep i) (nz i) (ret i) G K kg b pc
    exact ⟨s,ss,
      actual_spin_the_chosen_physical_crossing_and_its_one_inward_sphere_automatically_build_its_whole_ambient_spin_reference
        Uo G H hCo hLift inside sm (o i) s ss (sym i) (pos i) (jc i) (bands i) b pa,
      actual_spin_the_chosen_physical_crossing_and_its_one_inward_sphere_automatically_build_its_whole_ambient_spin_reference
        Vo K L lCo lLift otherInside sm (o i) s ss (sym i) (pos i) (jc i) (j.trans (bands i)) (j.symm b) pb⟩
  choose s ss ha hb using refs
  let side : Bool→Set M
    | false=>U
    | true=>V
  let Ahalf : (i : Bool)→ActualSpinOrdinaryAmbientHalf A (side i)
    | false=>H
    | true=>L
  let pick (x : M) : Bool⊕I := if a : x∈U then Sum.inl false else
    if b : ρ x∈U then Sum.inl true else Sum.inr (Classical.choose (cover x a b))
  have oSide (x : M) (b : Bool) : pick x=Sum.inl b↔x∈side b := by
    cases b <;> by_cases h : x∈U <;> by_cases k : ρ x∈U
    all_goals first | exact (sep x h k).elim | simp [pick,side,V,h,k,Set.mem_preimage]
  have oCross (x : M) (i : I) (h : pick x=Sum.inr i) :
      A.chart x=A.chart (o i) ∧ A.metric x=A.metric (o i) := by
    by_cases a : x∈U
    · simp [pick,a] at h
    · by_cases b : ρ x∈U
      · simp [pick,a,b] at h
      · have eq : Classical.choose (cover x a b)=i := by simpa only [pick,dite_eq_right a,dite_eq_right b,Sum.inr.injEq] using h
        exact written i x a b (eq ▸ Classical.choose_spec (cover x a b))
  have step (p : M) (b : Bool) (hp : p∈side b) : (A.chart p).source⊆side b := by
    cases b
    · exact inside p hp
    · exact otherInside p hp
  let R (i : I) : (b : Bool)→ActualSpinOneFixedAmbientCollarReference A (Ahalf b) (o i) (s i)
    | false=>Classical.choice (ha i)
    | true=>Classical.choice (hb i)
  obtain ⟨W,Fr,Cross,Lift⟩ :=
    actual_spin_two_exact_physical_halves_and_their_true_crossing_references_glue_their_entire_spin_bundle_on_the_same_double
      side (by
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact sep x hx hy) Ahalf o pick oSide step oCross disj s ss sym pos R
  have here (p : U) : pick p.val=Sum.inl false := (oSide _ false).mpr p.property
  let neg (p : U) : V := ⟨ρ p.val,by
    change ρ (ρ p.val) ∈ U
    rw [inv p.val]
    exact p.property⟩
  have there (p : U) : pick (ρ p.val)=Sum.inl true := (oSide _ true).mpr (neg p).property
  have rneg (p : U) : r (neg p)=p := Subtype.ext (inv p.val)
  have units (i : I) : s i=1 ∨ s i= -1 := by
    have q : (s i-1)*(s i+1)=0 := by nlinarith only [ss i]
    rcases mul_eq_zero.mp q with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linarith only [h])
  refine ⟨W,s,units,fun p=>(Fr p.val false (here p)).trans ((hCo p).trans (funext (gf p))),?_,?_,?_,?_⟩
  · intro p q x
    exact (Lift p.val q.val x.val false (here p) (here q)).trans ((hLift p q x).trans (gl p q x))
  · intro p y
    have M := (Fr _ true (there p)).trans (lCo (neg p))
    exact (congrFun M y).trans (by rw [kf (neg p) y,rneg p])
  · intro p q x
    exact (Lift _ _ _ true (there p) (there q)).trans
      ((lLift (neg p) (neg q) (neg x)).trans (by rw [kl (neg p) (neg q) (neg x),rneg p,rneg q,rneg x]))
  · intro x hx hρ
    let i := Classical.choose (cover x hx hρ)
    have own : pick x=Sum.inr i := by
      simp only [pick,dite_eq_right hx,dite_eq_right hρ,i]
    exact ⟨i,Classical.choose_spec (cover x hx hρ),fun y=>congrFun (Cross x i own) y⟩

#print axioms actual_spin_one_literal_original_orbit_lift_and_its_genuine_spherical_crossings_supply_the_entire_doubled_spin_bundle_with_its_own_true_seam_coframes
end
end EMClassification.Tod3.SpinEnd

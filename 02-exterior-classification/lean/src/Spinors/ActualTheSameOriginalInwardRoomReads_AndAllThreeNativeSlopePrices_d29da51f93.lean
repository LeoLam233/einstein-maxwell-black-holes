import integration_tod3.SpinActualLocalGenuineInwardNormalSlopesPayBothLinearFluxesWithoutGluingAnyCompetingBoundaryJets
import integration_tod3.SpinActualDoublePiecewiseSubtraction

/-! Local native expressions for the two physical Maxwell normal
pairings. A true global signed height contributes only its differential.
The individual vector representatives across the original side of the
face are used in their common original room; there is no Maxwell field
or switched derivative constructed on the reflected side. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_written_scalar_differential_pairs_its_true_vector_in_the_same_native_coordinates
    (f : SpaceModel→ℝ) (x v : SpaceModel) :
    dot (fun i=>normCutSpatialPartial f x i) v.ofLp=fderiv ℝ f x v := by
  rw [actual_native_spin_dot_as_sum]
  conv_rhs => rw [←sum_smul_endUnitAxis v]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ f x (endUnitAxis i))*v i=v i*(fderiv ℝ f x (endUnitAxis i))
  exact mul_comm _ _

theorem actual_spin_the_genuine_inward_vector_representative_reads_the_actual_normal_pairing_in_the_same_fixed_parent_chart
    (s : M→ℝ) (ss : restActualSpatialWrittenSmooth A s) (J : M→SpaceModel)
    (V : SpaceModel→SpaceModel) (p x : M) (xp : x∈(A.chart p).source)
    (R : (J x).ofLp=actualNativeSpatialVectorPull (A.transition x p)
      (fun y=>(V y).ofLp) (A.chart x x)) :
    actualDoubleSwitchedPairing (A:=A) J s x=
      (fderiv ℝ (s ∘ (A.chart p).symm) (A.chart p x)) (V (A.chart p x)) := by
  let e := A.chart x
  let c := A.chart p
  let F := A.transition x p
  let z := e x
  let q := c x
  let s₀ := s ∘ e.symm
  let s₁ := s ∘ c.symm
  have xs := A.memSource x
  have zs : z∈e.target := e.map_source xs
  have qs : q∈c.target := c.map_source xp
  have read : F z=q := A.transition_reads xs
  have FE : s₀=ᶠ[𝓝 z] s₁ ∘ F :=
    (actual_spatialAtlas_local_written_overlap A x p x ⟨xs,xp⟩).mono (fun y hy=>by
      change s (e.symm y)=s (c.symm (c (e.symm y)))
      rw [c.left_inv hy.2.2])
  have fd := A.transitionDiff x p x ⟨xs,xp⟩
  have sd : DifferentiableAt ℝ s₁ (F z) := by
    rw [read]
    exact (((ss p) q qs).contDiffAt (c.open_target.mem_nhds qs)).differentiableAt (by simp)
  let L := actualSpatialJacobian F z
  have gram : A.metric x z=L.transpose*(A.metric p q)*L := by
    have h := A.metricTransition x p x ⟨xs,xp⟩
    change A.metric x z=L.transpose*(A.metric p (F z))*L at h
    rwa [read] at h
  have inv : IsUnit L.det := isUnit_iff_ne_zero.mpr (fun h=>by
    have E := congrArg Matrix.det gram
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h,zero_mul,zero_mul] at E
    exact (A.metricPositive x z zs).ne' E)
  have C := actual_spatial_cotangent_chain_vector_pair s₁ F (fun y=>(V y).ofLp) z fd sd inv
  have d (i : Ix3) : normCutSpatialPartial s₀ z i=normCutSpatialPartial (s₁ ∘ F) z i :=
    congrArg (fun G : SpaceModel→L[ℝ]ℝ=>G (endUnitAxis i)) FE.fderiv_eq
  unfold actualDoubleSwitchedPairing
  change fderiv ℝ s₀ z (J x)=fderiv ℝ s₁ q (V q)
  rw [←actual_spin_written_scalar_differential_pairs_its_true_vector_in_the_same_native_coordinates s₀ z,
    (show (fun i=>normCutSpatialPartial s₀ z i)=(fun i=>normCutSpatialPartial (s₁ ∘ F) z i) from funext d),R,C,read,
    actual_spin_written_scalar_differential_pairs_its_true_vector_in_the_same_native_coordinates]

theorem actual_spin_the_true_fixed_room_gives_both_smooth_original_normal_pairing_representatives_without_a_new_scalar_trace
    (s : M→ℝ) (ss : restActualSpatialWrittenSmooth A s) (p : M)
    (W : Set SpaceModel) (Wo : IsOpen W) (Wt : W⊆(A.chart p).target)
    (E Z : M→SpaceModel) (E₀ Z₀ : SpaceModel→SpaceModel)
    (Es : ContDiffOn ℝ ∞ E₀ W) (Zs : ContDiffOn ℝ ∞ Z₀ W) :
    let P := fun (V : SpaceModel→SpaceModel) y=>fderiv ℝ (s ∘ (A.chart p).symm) y (V y)
    ContDiffOn ℝ ∞ (P E₀) W ∧ ContDiffOn ℝ ∞ (P Z₀) W ∧
      ∀ x,x∈(A.chart p).source→A.chart p x∈W→
        (E x).ofLp=actualNativeSpatialVectorPull (A.transition x p) (fun y=>(E₀ y).ofLp) (A.chart x x) →
        (Z x).ofLp=actualNativeSpatialVectorPull (A.transition x p) (fun y=>(Z₀ y).ofLp) (A.chart x x) →
        actualDoubleSwitchedPairing (A:=A) E s x=P E₀ (A.chart p x) ∧
        actualDoubleSwitchedPairing (A:=A) Z s x=P Z₀ (A.chart p x) := by
  intro P
  have ds := ((ss p).mono Wt).fderiv_of_isOpen Wo (by simp : ∞+1≤∞)
  refine ⟨ds.clm_apply Es,ds.clm_apply Zs,fun x xp _ er zr=>?_⟩
  exact ⟨actual_spin_the_genuine_inward_vector_representative_reads_the_actual_normal_pairing_in_the_same_fixed_parent_chart
    s ss E E₀ p x xp er,
    actual_spin_the_genuine_inward_vector_representative_reads_the_actual_normal_pairing_in_the_same_fixed_parent_chart
      s ss Z Z₀ p x xp zr⟩

theorem actual_spin_one_genuine_local_angular_room_pays_all_three_required_inward_slope_prices_before_taking_a_compact_bound
    {Ω : Type*} [TopologicalSpace Ω]
    (S : ℝ) (u v t z : Ω×ℝ→ℝ)
    (R : ∀ p∈((univ : Set Ω)×ˢIcc (0:ℝ) S),
      ∃ (O : Set (Ω×ℝ)) (W : Set SpaceModel) (c k : Ω×ℝ→SpaceModel) (u₀ v₀ t₀ z₀ : SpaceModel→ℝ),
        IsOpen O ∧ p∈O ∧ IsOpen W ∧ ContinuousOn c O ∧ ContinuousOn k O ∧ MapsTo c O W ∧
        ContDiffOn ℝ ∞ u₀ W ∧ ContDiffOn ℝ ∞ v₀ W ∧ ContDiffOn ℝ ∞ t₀ W ∧ ContDiffOn ℝ ∞ z₀ W ∧
        ∀ q∈O,q.2∈Ioo (0:ℝ) S→
          u q=u₀ (c q) ∧ v q=v₀ (c q) ∧ t q=t₀ (c q) ∧ z q=z₀ (c q) ∧
          HasDerivAt (fun a=>c (q.1,a)) (k q) q.2) :
    ActualInwardLocalNormalSlopeBound S (fun q=>u q-v q) ∧
      ActualInwardLocalNormalSlopeBound S t ∧ ActualInwardLocalNormalSlopeBound S z := by
  refine ⟨?_,?_,?_⟩
  · apply actual_spin_the_same_native_scalar_room_and_genuine_outward_coordinate_provide_the_original_inward_normal_slope_without_gluing
    intro p hp
    obtain ⟨O,W,c,k,U,V,T,Z,Oo,po,Wo,cs,ks,ct,us,vs,_,_,rep⟩ := R p hp
    refine ⟨O,W,c,k,fun y=>U y-V y,Oo,po,Wo,cs,ks,ct,us.sub vs,fun q h r=>?_⟩
    obtain ⟨e,f,_,_,k₀⟩ := rep q h r
    exact ⟨congrArg₂ (·-·) e f,k₀⟩
  · apply actual_spin_the_same_native_scalar_room_and_genuine_outward_coordinate_provide_the_original_inward_normal_slope_without_gluing
    intro p hp
    obtain ⟨O,W,c,k,U,V,T,Z,Oo,po,Wo,cs,ks,ct,_,_,ts,_,rep⟩ := R p hp
    refine ⟨O,W,c,k,T,Oo,po,Wo,cs,ks,ct,ts,fun q h r=>?_⟩
    exact ⟨(rep q h r).2.2.1,(rep q h r).2.2.2.2⟩
  · apply actual_spin_the_same_native_scalar_room_and_genuine_outward_coordinate_provide_the_original_inward_normal_slope_without_gluing
    intro p hp
    obtain ⟨O,W,c,k,U,V,T,Z,Oo,po,Wo,cs,ks,ct,_,_,_,zs,rep⟩ := R p hp
    refine ⟨O,W,c,k,Z,Oo,po,Wo,cs,ks,ct,zs,fun q h r=>?_⟩
    exact ⟨(rep q h r).2.2.2.1,(rep q h r).2.2.2.2⟩

#print axioms actual_spin_the_genuine_inward_vector_representative_reads_the_actual_normal_pairing_in_the_same_fixed_parent_chart
#print axioms actual_spin_the_true_fixed_room_gives_both_smooth_original_normal_pairing_representatives_without_a_new_scalar_trace
#print axioms actual_spin_one_genuine_local_angular_room_pays_all_three_required_inward_slope_prices_before_taking_a_compact_bound
end
end EMClassification.Tod3.SpinEnd

import TOD4_TOD5_S1_ACTUAL_THE_OLD_SMOOTH_ANNULAR_WEDGE_PAYS_A_STRICT_FULL_NATIVE_CONORMAL_MARGIN_ON_ITS_OWN_COMPACT_PORTION_R5
import TOD4_TOD5_S1_ACTUAL_THE_FIXED_TRUE_CUTOFF_PRODUCES_SMOOTH_NATIVE_DONORS_ON_ALL_ITS_REAL_COMPACT_RECEIVING_TARGETS_R7

namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 14000000 in
/-- The same priced physical writer owns every old smoothness and
cone price on the compact visible transition (and the compact exact
shelf cells). Being in the original DOC is read on the true copied
weak point; no extraneous smooth extension or new timelike direction
is used in the cutoff transition. -/
theorem ActualS1WrittenPhysicalWeakRoom.actual_the_transition_and_exact_annular_cells_pay_the_true_old_native_conormal_from_their_own_visible_DOC_points
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (x : M)→TVec x}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {T : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P F : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r T))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r T)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r T τ id D P F E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r T τ E P F D e W)
    (B : Set X) (copy : ∀ z∈B∩closure E,π z∈H.outside→z∈E)
    (DE : D=Quotient.mk (actualS1ShortLocalFlowSetoid U φ r T) '' (Subtype.val ⁻¹' E))
    (A Y Y' : Set SpaceModel) (K : Set ActualS1NativeProductModel) (c : ActualS1NativeProductModel→ℝ)
    (AC : IsCompact A) (AY : A⊆Y)
    (read : ∀ z∈A,z∈N.Z∧N.lo z≤N.hi z∧
      (W.γ (e.symm z)).val∈B∧π (W.γ (e.symm z)).val∈H.outside) :
    let u := W.h∘e.symm
    let g := actualS1NativeProductMetric (coordTensor H.g N.m) N.F
    ActualS1NativePreSmoothingRoom u c g Y Y' K →
    (∀ z∈A,ContDiffAt ℝ ∞ u z) ∧
    ∃ m>0,∀ z∈A,∀ v : ActualS1NativeProductModel,g (u z,z) v v≤0→
      g (u z,z) v (1,0)<0→m*‖v‖≤v.1-fderiv ℝ u z v.2 := by
  intro u g R
  have receipt (z : SpaceModel) (Z : z∈A) :=
    N.actual_a_closed_contact_over_an_original_visible_buffer_point_is_the_true_smooth_old_section
      B copy DE z (read z Z).1 (read z Z).2.1 (read z Z).2.2.1 (read z Z).2.2.2
  have old (z : SpaceModel) (Z : z∈A) : ContDiffAt ℝ ∞ u z := (receipt z Z).2.2.1
  refine ⟨old,?_⟩
  apply actualS1_the_true_smooth_contact_on_one_compact_original_annular_room_pays_its_unmoved_full_conormal_margin
    A AC u (fun z Z=>(old z Z).continuousAt.continuousWithinAt)
    (fun z Z=>((old z Z).continuousAt_fderiv (by simp)).continuousWithinAt)
    K g R.metricLip.continuousOn
    (fun z Z=>R.buffer z (AY Z) (u z) (by simpa only [sub_self,abs_zero] using R.tube_pos.le))
    R.κ R.κ_pos (fun z Z v V Q H=>by
      simpa only [neg_mul] using R.futureCone z Z v V Q H)
  intro z Z v Vq Vt
  let a := extChartAt STModel N.m
  let Xq := (u z,z)
  let J := fderiv ℝ N.F Xq
  let G := coordTensor H.g N.m
  let Fq := N.F Xq
  let Time := writtenTime H.timeDirection N.m
  have Wz : e.symm z∈W.O := by rw [N.Oread]; exact ⟨z,(read z Z).1,rfl⟩
  have Jw : u z∈W.J := N.heightInClock _ ⟨(N.visible _ Wz).2.mpr (by
    rw [e.right_inv (N.ZE (read z Z).1)]
    exact (read z Z).2.1),Wz⟩
  obtain ⟨_,S,write,phys,w,dw,timelike⟩ := N.native Xq ⟨Jw,(read z Z).1⟩
  have Ftarget : Fq∈a.target := by
    change N.F Xq∈a.target
    rw [write]
    exact a.map_source phys
  have JL : HasDerivAt (fun t : ℝ=>N.F (t,z)) (J (1,0)) (u z) := by
    have path : HasDerivAt (fun t : ℝ=>(t,z)) (1,0) (u z) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact (S.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ path
  have evt : ChartTimelike G Time Fq (J (1,0)) := (JL.unique dw).symm ▸ timelike
  let k := J v
  let q := chartB G Fq
  have sq : q k k≤0 := Vq
  have see : q k (J (1,0))<0 := Vt
  have C : ChartCone G a.target Time :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
      H.timelike_direction N.m Subset.rfl
  have vk : k≠0 := by
    intro Eq
    rw [Eq,map_zero,_root_.zero_apply] at see
    exact (lt_irrefl _ see)
  have Vpos : q k (Time Fq)<0 := by
    by_contra! notPos
    have notZero : q k (Time Fq)≠0 := C.pair_ne_zero Ftarget vk sq (C.time _ Ftarget)
    have n : 0<q k (Time Fq) := lt_of_le_of_ne notPos notZero.symm
    have minus : ChartCausal G Time Fq (-k) := by
      change q (-k) (-k)≤0∧q (-k) (Time Fq)<0
      simp only [map_neg,neg_apply,neg_neg]
      exact ⟨sq,neg_lt_zero.mpr n⟩
    have opposite := C.future_pair Ftarget minus evt
    change q (-k) (J (1,0))<0 at opposite
    rw [map_neg,neg_apply] at opposite
    linarith only [opposite,see]
  exact (receipt z Z).2.2.2 v ⟨sq,Vpos⟩

set_option maxHeartbeats 18000000 in
/-- After fixing the one original cutoff, the real native smoothing
family offers both of the prescribed donor types at the same deformation
and at arbitrary common value accuracy. Exact cells can be used on
a whole open old shelf, not only for the value at the outer rim. All
other cells use the inward approximation of the same actual moved
height. The old smoothness/strictness on each compact transition and
exact cell is precisely the true native receipt above. -/
theorem actualS1_the_same_finite_true_cutoff_offers_both_exact_old_shelf_donors_and_inward_smooth_donors_with_one_real_price
    {I : Type*} [Fintype I]
    (Y V Vparent Inner Kt : I→Set SpaceModel)
    (Vo : ∀ i,IsOpen (V i)) (Io : ∀ i,IsOpen (Inner i)) (VC : ∀ i,IsCompact (closure (V i)))
    (VP : ∀ i,V i⊆Vparent i) (CVY : ∀ i,closure (V i)⊆Y i)
    (KtV : ∀ i,Kt i⊆closure (V i))
    (K : I→Set ActualS1NativeProductModel) (KC : ∀ i,IsCompact (K i)) (KV : ∀ i,Convex ℝ (K i))
    (u χ : I→SpaceModel→ℝ) (τ : I→ActualS1NativeProductModel→ℝ)
    (g : I→ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (R : ∀ i,ActualS1NativePreSmoothingRoom (u i) (τ i) (g i) (Y i) (Vparent i) (K i))
    (χS : ∀ i q,q∈K i→ContDiffAt ℝ ∞ (χ i) q.2)
    (τS : ∀ i q,q∈K i→ContDiffAt ℝ ∞ (τ i) q)
    (valid : ∀ i x,x∈Y i→χ i x∈Icc (0:ℝ) 1)
    (one : ∀ i x,x∈Inner i→χ i x=1)
    (Exact : I→Prop)
    (flat : ∀ i,Exact i→∀ x∈Kt i,χ i x=0)
    (oldS : ∀ i x,x∈closure (V i)\Inner i ∨ (Exact i∧x∈Kt i)→ContDiffAt ℝ ∞ (u i) x)
    (m : ℝ) (m₀ : 0<m)
    (old : ∀ i x,x∈closure (V i)\Inner i ∨ (Exact i∧x∈Kt i)→∀ v : ActualS1NativeProductModel,
      g i (u i x,x) v v≤0→g i (u i x,x) v (1,0)<0→m*‖v‖≤v.1-fderiv ℝ (u i) x v.2)
    (d : I→SpaceModel) (e : I→ℝ) (ep : ∀ i,0<e i)
    (fit : ∀ i ε,ε∈Ioo (0:ℝ) (e i)→∀ x∈Kt i,∀ y : SpaceModel,‖y‖≤ε→x+ε•d i-y∈V i) :
    ∃ a>0,∃ ε₀>0,∀ ε∈Ioo (0:ℝ) ε₀,∃ μ>0,
      let w := fun i x=>u i x-ε*(χ i x*Real.sinh (a*τ i (u i x,x)))
      (∀ i x,x∈Y i→|w i x-u i x|≤(R i).tube/2∧(w i x,x)∈K i) ∧
      ∀ i b,b>0→∃ h : SpaceModel→ℝ,
        ((Exact i∧h=u i)∨(¬Exact i∧ContDiff ℝ ∞ h))∧
        ∀ x∈Kt i,ContDiffAt ℝ ∞ h x∧|h x-w i x|≤b∧(h x,x)∈K i∧
          ∀ v : ActualS1NativeProductModel,‖v‖=1→g i (h x,x) v v≤0→g i (h x,x) v (1,0)≤0→
            μ≤v.1-fderiv ℝ h x v.2 := by
  classical
  obtain ⟨a,a₀,ε₀,E₀,doit⟩ :=
    actualS1_one_genuine_cutoff_produces_arbitrarily_accurate_actual_cone_smoothers_for_the_finite_native_targets
      Y V Vparent Inner Kt Vo Io VC VP CVY KtV K KC KV u χ τ g R χS τS valid one
      (fun i x X=>oldS i x (Or.inl X)) m m₀ (fun i x X=>old i x (Or.inl X)) d e ep fit
  refine ⟨a,a₀,ε₀,E₀,?_⟩
  intro ε Eε
  let w := fun i x=>u i x-ε*(χ i x*Real.sinh (a*τ i (u i x,x)))
  obtain ⟨δ,δ₀,moved,nonexact⟩ := doit ε Eε
  let μ := min δ m
  refine ⟨μ,lt_min δ₀ m₀,moved,?_⟩
  intro i b b₀
  by_cases H : Exact i
  · refine ⟨u i,Or.inl ⟨H,rfl⟩,?_⟩
    intro x X
    have hw : w i x=u i x := by simp [w,flat i H x X]
    have qK : (u i x,x)∈K i := by
      have he : (w i x,x)∈K i := (moved i x (CVY i (KtV i X))).2
      rwa [hw] at he
    have close : |u i x-w i x|≤b := by rw [hw,sub_self,abs_zero]; exact b₀.le
    refine ⟨oldS i x (Or.inr ⟨H,X⟩),close,qK,?_⟩
    intro v Vn Vq Vt
    have vt : g i (u i x,x) v (1,0)<0 := ((R i).futureCone _ qK v Vn Vq Vt).trans_lt
      (by linarith only [(R i).κ_pos])
    have low := old i x (Or.inr ⟨H,X⟩) v Vq vt
    rw [Vn,mul_one] at low
    exact (min_le_right _ _).trans low
  · obtain ⟨h,hs,pay⟩ := nonexact i b b₀
    refine ⟨h,Or.inr ⟨H,hs⟩,?_⟩
    intro x X
    obtain ⟨err,qK,margin⟩ := pay x X
    exact ⟨hs.contDiffAt,err.le,qK,fun v V Q T=>(min_le_left _ _).trans (margin v V Q T)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1WrittenPhysicalWeakRoom.actual_the_transition_and_exact_annular_cells_pay_the_true_old_native_conormal_from_their_own_visible_DOC_points
#print axioms EMClassification.Tod4.actualS1_the_same_finite_true_cutoff_offers_both_exact_old_shelf_donors_and_inward_smooth_donors_with_one_real_price

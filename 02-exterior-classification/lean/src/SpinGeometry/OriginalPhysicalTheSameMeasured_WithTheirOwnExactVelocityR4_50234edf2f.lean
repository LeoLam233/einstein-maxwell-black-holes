import C30RSeatSpin.OriginalPhysicalTheSameSmoothAngularMetricMakesItsOwnGenuineUnitTangentFamilyCompactR3
import C30RSeatSpin.OriginalPhysicalTheSameFiniteAngularPointWriterHasItsContinuousTrueTimeDerivativeInEveryRealReceivingRoomR2
import C30RSeatSpin.OriginalPhysicalTheCompactWholeAngularFamilyRetainsOneUniformTwoSidedNativeMoveWidthAndItsExactOppositeDirection

/-! Write each true measured tangent direction using the same original
charts. Smooth scalar weights live on the actual angle and sum to one.
The written first vector therefore is the original tangent column, as
read in any receiving chart, rather than a newly chosen velocity on
an auxiliary sphere. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology Bundle
open scoped Topology Manifold ContDiff BigOperators
open ActualNativeSupportedAngularMove
noncomputable section
set_option autoImplicit false

local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Ang X] [IsManifold Jℝ ∞ X]
local notation "TX" => TangentBundle Jℝ X

abbrev ActualMeasuredNativeAngularDirection (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ) :=
  {z : TX // actualNativeAngularMeasuredLength γ z=1}

def actualMeasuredNativeAngularBase (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ) :
    C(ActualMeasuredNativeAngularDirection γ,X) :=
  ⟨fun z=>z.val.1,(FiberBundle.continuous_proj Ang (TangentSpace Jℝ)).comp continuous_subtype_val⟩

def actualMeasuredNativeAngularOpposite (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ) (z : ActualMeasuredNativeAngularDirection γ) :
    ActualMeasuredNativeAngularDirection γ := by
  refine ⟨⟨z.val.1,-z.val.2⟩,?_⟩
  let v : Ang := z.val.2
  change Real.sqrt (γ z.val.1 (-v) (-v))=1
  simp only [map_neg,neg_apply,neg_neg]
  exact z.property

private theorem actual_native_angular_rechart_derivative_composes_in_its_own_three_physical_rooms
    (a b c : OpenPartialHomeomorph X Ang) (x : X) (ha : x∈a.source) (hb : x∈b.source) (hc : x∈c.source)
    (sab : ContDiffOn ℝ ∞ (b ∘ a.symm) (a.target∩a.symm ⁻¹' b.source))
    (sbc : ContDiffOn ℝ ∞ (c ∘ b.symm) (b.target∩b.symm ⁻¹' c.source)) (v : Ang) :
    fderiv ℝ (c ∘ b.symm) (b x) (fderiv ℝ (b ∘ a.symm) (a x) v) =
      fderiv ℝ (c ∘ a.symm) (a x) v := by
  let U := a.target∩a.symm ⁻¹' b.source
  let V := b.target∩b.symm ⁻¹' c.source
  have uu : IsOpen U := a.symm.continuousOn.isOpen_inter_preimage a.open_target b.open_source
  have vv : IsOpen V := b.symm.continuousOn.isOpen_inter_preimage b.open_target c.open_source
  have xa : a x∈U := ⟨a.map_source ha,by simpa only [mem_preimage,a.left_inv ha] using hb⟩
  have xb : b x∈V := ⟨b.map_source hb,by simpa only [mem_preimage,b.left_inv hb] using hc⟩
  have d₁ : DifferentiableAt ℝ (b ∘ a.symm) (a x) :=
    (sab.contDiffAt (uu.mem_nhds xa)).differentiableAt (by simp)
  have d₂ : DifferentiableAt ℝ (c ∘ b.symm) ((b ∘ a.symm) (a x)) := by
    rw [Function.comp_apply,a.left_inv ha]
    exact (sbc.contDiffAt (vv.mem_nhds xb)).differentiableAt (by simp)
  have e : ((c ∘ b.symm) ∘ (b ∘ a.symm))=ᶠ[𝓝 (a x)] (c ∘ a.symm) := by
    filter_upwards [uu.eventually_mem xa] with y hy
    change c (b.symm (b (a.symm y)))=c (a.symm y)
    rw [b.left_inv hy.2]
  have eq := DFunLike.congr_fun (((d₂.hasFDerivAt.comp (a x) d₁.hasFDerivAt).congr_of_eventuallyEq e.symm).fderiv) v
  simpa only [ContinuousLinearMap.comp_apply,Function.comp_apply,a.left_inv ha] using eq.symm

private theorem actual_native_angular_true_velocity_recharts_to_the_same_other_angular_tangent_column
    (p q : X) (z : TX) (hp : z.1∈(chartAt Ang p).source) (hq : z.1∈(chartAt Ang q).source)
    (smooth : ∀ i j : X,ContDiffOn ℝ ∞ ((chartAt Ang j) ∘ (chartAt Ang i).symm)
      ((chartAt Ang i).target ∩ (chartAt Ang i).symm ⁻¹' (chartAt Ang j).source)) :
    fderiv ℝ ((chartAt Ang q) ∘ (chartAt Ang p).symm) (chartAt Ang p z.1)
      ((actualNativeAngularTangentTrivialization p) z).2 =
        ((actualNativeAngularTangentTrivialization q) z).2 := by
  let x := z.1
  have full : range Jℝ = (univ : Set Ang) := by
    ext y
    exact ⟨fun _=>mem_univ _,fun _=>⟨y,rfl⟩⟩
  have read (c : X) : (actualNativeAngularTangentTrivialization c z).2 =
      fderiv ℝ ((chartAt Ang c) ∘ (chartAt Ang x).symm) (chartAt Ang x x) z.2 := by
    change (trivializationAt Ang (TangentSpace Jℝ) c z).2=_
    rw [TangentBundle.trivializationAt_apply]
    change fderivWithin ℝ ((chartAt Ang c) ∘ (chartAt Ang x).symm) (range Jℝ) (chartAt Ang x x) z.2=_
    rw [full,fderivWithin_univ]
  rw [read,read]
  exact actual_native_angular_rechart_derivative_composes_in_its_own_three_physical_rooms
    (chartAt Ang x) (chartAt Ang p) (chartAt Ang q) x (mem_chart_source Ang x) hp hq (smooth x p) (smooth p q) z.2

theorem the_same_original_angular_unit_directions_generate_finitely_many_true_chart_moves_whose_sum_writes_their_own_nonzero_tangent_in_every_selected_receiver
    [CompactSpace X] [T2Space X] (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (smooth : ∀ i j : X,ContDiffOn ℝ ∞ ((chartAt Ang j) ∘ (chartAt Ang i).symm)
      ((chartAt Ang i).target ∩ (chartAt Ang i).symm ⁻¹' (chartAt Ang j).source)) :
    let Z := ActualMeasuredNativeAngularDirection γ
    let b := actualMeasuredNativeAngularBase γ
    ∃ (J : Finset X) (P : ↥J → ActualNativeSupportedAngularMove (E:=Ang) b),
      (∀ i,(P i).room=chartAt Ang i.val) ∧
      (∀ i z,(P i).velocity (actualMeasuredNativeAngularOpposite γ z) = -( P i).velocity z) ∧
      (∀ z : Z,∃ i,b z∈(P i).room.source) ∧
      ∀ (z : Z) (i : ↥J),b z∈(P i).room.source →
        let v := (actualNativeAngularTangentTrivialization i.val z.val).2
        v ≠ 0 ∧ HasDerivAt (fun t : ℝ=>(P i).room
          (actualFiniteOriginalAngularPointWriter ((Finset.univ : Finset ↥J).toList.map P) (t,z))) v 0 := by
  classical
  intro Z b
  obtain ⟨J,f,sub,whole,cover⟩ :=
    the_same_compact_original_smooth_angular_atlas_has_finitely_many_native_rooms_with_their_own_closed_supports_and_exact_smooth_weights (X:=X)
  let τ (i : ↥J) := actualNativeAngularTangentTrivialization i.val
  let a (i : ↥J) := chartAt Ang i.val
  let weight (i : ↥J) (z : Z) := f i (b z)
  let vel (i : ↥J) (z : Z) := weight i z • (τ i z.val).2
  let S (i : ↥J) : Set Z := b ⁻¹' tsupport (f i)
  let T (i : ↥J) : Set Z := b ⁻¹' (a i).source
  have off (i : ↥J) (z : Z) (hz : z∉S i) : weight i z=0 := by
    by_contra h
    exact hz (subset_tsupport _ h)
  have sto (i : ↥J) : S i⊆T i := fun _ h=>sub i h
  have vc (i : ↥J) : Continuous (vel i) := by
    have wc : Continuous (weight i) :=
      (f i).contMDiff.continuous.comp b.continuous
    have pt : ContinuousOn (fun z : Z=>τ i z.val) (T i) :=
      (τ i).continuousOn.comp continuous_subtype_val.continuousOn
        (fun _ hz=>(τ i).mem_source.2 hz)
    have c₀ : ContinuousOn (vel i) (T i) := wc.continuousOn.smul pt.snd
    have c₁ : ContinuousOn (vel i) (S i)ᶜ := by
      have c : ContinuousOn (fun _ : Z=>(0:Ang)) (S i)ᶜ := continuousOn_const
      apply c.congr
      intro z hz
      change weight i z • (τ i z.val).2=0
      rw [off i z hz,zero_smul]
    have e : T i∪(S i)ᶜ = univ := by
      apply eq_univ_of_univ_subset
      intro z _
      by_cases hz : z∈S i
      · exact Or.inl (sto i hz)
      · exact Or.inr hz
    have ht : IsOpen (T i) := (a i).open_source.preimage b.continuous
    have hs : IsOpen (S i)ᶜ := ((isClosed_tsupport _).preimage b.continuous).isOpen_compl
    have c := c₀.union_of_isOpen c₁ ht hs
    rw [e] at c
    exact continuousOn_univ.mp c
  let P (i : ↥J) : ActualNativeSupportedAngularMove (E:=Ang) b := {
    room := a i
    support := S i
    supportClosed := (isClosed_tsupport _).preimage b.continuous
    velocity := ⟨vel i,vc i⟩
    reads := sto i
    off := fun z hz=>by change vel i z=0; simp only [vel,off i z hz,zero_smul] }
  refine ⟨J,P,fun _=>rfl,?_,?_,?_⟩
  · intro i z
    let y := actualMeasuredNativeAngularOpposite γ z
    have wb : b y=b z := rfl
    by_cases hz : z∈T i
    · have hy : y∈T i := hz
      change weight i y • (τ i y.val).2=-(weight i z • (τ i z.val).2)
      have neg : (τ i y.val).2=-(τ i z.val).2 := by
        change (τ i ⟨z.val.1,-z.val.2⟩).2=-(τ i z.val).2
        rw [←(τ i).continuousLinearMapAt_apply_of_mem (R:=ℝ) (show z.val.1∈(τ i).baseSet from hz) (-z.val.2),
          ←(τ i).continuousLinearMapAt_apply_of_mem (R:=ℝ) (show z.val.1∈(τ i).baseSet from hz) z.val.2,map_neg]
      rw [neg,show weight i y=weight i z from congrArg (f i) wb,smul_neg]
    · have o₁ : z∉S i := fun h=>hz (sto i h)
      have o₂ : y∉S i := fun h=>hz (sto i h)
      change vel i y= -vel i z
      rw [show vel i y=0 from (P i).off y o₂,show vel i z=0 from (P i).off z o₁,neg_zero]
  · intro z
    obtain ⟨i,_,h⟩ := cover (b z)
    exact ⟨i,h⟩
  · intro z i zi
    let g := a i
    let x := b z
    let v : Ang := (τ i z.val).2
    have realV : v ≠ 0 := by
      have hnat : z.val.1∈(τ i).baseSet := zi
      intro hv
      have h := (τ i).symmL_continuousLinearMapAt (R:=ℝ) hnat z.val.2
      rw [(τ i).continuousLinearMapAt_apply_of_mem (R:=ℝ) hnat z.val.2,show (τ i z.val).2=0 from hv,map_zero] at h
      let u : Ang := z.val.2
      have ut : u=0 := h.symm
      have hγ : Real.sqrt (γ x u u)=1 := z.property
      simp [ut] at hγ
    change v≠0 ∧ HasDerivAt (fun t : ℝ=>(P i).room
      (actualFiniteOriginalAngularPointWriter ((Finset.univ : Finset ↥J).toList.map P) (t,z))) v 0
    refine ⟨realV,?_⟩
    let L := (Finset.univ : Finset ↥J).toList
    let Q := L.map P
    let U (M : ActualNativeSupportedAngularMove (E:=Ang) b) := fderiv ℝ (M.room ∘ g.symm) (g x)
    let V (M : ActualNativeSupportedAngularMove (E:=Ang) b) := fderiv ℝ (g ∘ M.room.symm) (M.room x)
    have native (j : ↥J) (hj : x∈(a j).source) :
        HasFDerivAt ((P j).room ∘ g.symm) (U (P j)) (g x) ∧
        HasFDerivAt (g ∘ (P j).room.symm) (V (P j)) ((P j).room x) ∧
        ∀w : Ang,V (P j) (U (P j) w)=w := by
      have gx : x∈g.source := zi
      have H₁ : g x∈g.target∩g.symm ⁻¹' (a j).source := by
        refine ⟨g.map_source gx,?_⟩
        change g.symm (g x)∈(a j).source
        rw [g.left_inv gx]
        exact hj
      have H₂ : a j x∈(a j).target∩(a j).symm ⁻¹' g.source := by
        refine ⟨(a j).map_source hj,?_⟩
        change (a j).symm (a j x)∈g.source
        rw [(a j).left_inv hj]
        exact gx
      have O₁ := g.symm.continuousOn.isOpen_inter_preimage g.open_target (a j).open_source
      have O₂ := (a j).symm.continuousOn.isOpen_inter_preimage (a j).open_target g.open_source
      refine ⟨((smooth i.val j.val).contDiffAt (O₁.mem_nhds H₁)).differentiableAt (by simp) |>.hasFDerivAt,
        ((smooth j.val i.val).contDiffAt (O₂.mem_nhds H₂)).differentiableAt (by simp) |>.hasFDerivAt,?_⟩
      intro w
      have h := actual_native_angular_rechart_derivative_composes_in_its_own_three_physical_rooms
        g (a j) g x zi hj zi (smooth i.val j.val) (smooth j.val i.val) w
      have germ : (g ∘ g.symm)=ᶠ[𝓝 (g x)] (id : Ang→Ang) :=
        (g.open_target.eventually_mem (g.map_source zi)).mono (fun y hy=>g.right_inv hy)
      rw [germ.fderiv_eq,(hasFDerivAt_id (g x)).fderiv] at h
      exact h
    have full : ∀ M∈Q,z∈M.support →
        HasFDerivAt (M.room ∘ g.symm) (U M) (g x) ∧
        HasFDerivAt (g ∘ M.room.symm) (V M) (M.room x) ∧
        ∀w : Ang,V M (U M w)=w := by
      intro M mM hM
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mM
      exact native j (sto j hM)
    have one (j : ↥J) : V (P j) ((P j).velocity z)=weight j z • v := by
      by_cases hz : z∈S j
      · change V (P j) (weight j z • (τ j z.val).2)=_
        rw [map_smul]
        exact congrArg (fun t : Ang=>weight j z • t)
          (actual_native_angular_true_velocity_recharts_to_the_same_other_angular_tangent_column
            j.val i.val z.val (sto j hz) zi smooth)
      · rw [(P j).off z hz,map_zero,off j z hz,zero_smul]
    have hsum : (Q.map (fun M=>V M (M.velocity z))).sum=v := by
      rw [List.map_map]
      simp only [Function.comp_def,one]
      have coeL : (L : Multiset ↥J) = (Finset.univ : Finset ↥J).val := by
        simp [L,Finset.toList]
      change (Multiset.map (fun j=>weight j z • v) (L : Multiset ↥J)).sum=v
      rw [coeL]
      change (∑ j : ↥J,weight j z • v)=v
      rw [←Finset.sum_smul]
      change ((∑ j : ↥J,f j x) : ℝ) • v=v
      rw [whole x,one_smul]
    have D := the_derivative_of_the_same_finite_original_angular_writer_is_the_sum_of_the_unchanged_physical_velocity_columns
      Q z g zi U V full
    rw [hsum] at D
    exact D

#print axioms the_same_original_angular_unit_directions_generate_finitely_many_true_chart_moves_whose_sum_writes_their_own_nonzero_tangent_in_every_selected_receiver
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

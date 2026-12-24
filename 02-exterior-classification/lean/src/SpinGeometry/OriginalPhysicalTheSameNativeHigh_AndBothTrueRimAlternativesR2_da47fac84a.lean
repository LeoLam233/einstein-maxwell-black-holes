import C30RSeatSpin.OriginalPhysicalTheActualVertexSectorCapHasTheSameTwoNativeRimTestsWithoutAnyRadiusLossR2

/-! Cut the actual star by the same high and low tests as the opposite
dual disk. Only a primal edge incident to the maximizing vertex can
reach the required three-quarter mass. This gives an exact radial
description with the original maximum tie and the original cut as the
two, and only the two, portions of its rim. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}
namespace ActualNativeAngularTreeCotree
variable (D : ActualNativeAngularTreeCotree R)

def nativePrimalCompanion (v : R.ActiveVertex) (j : K) : Prop :=
  ∃e∈D.primal,e.val={v.val,j}

def nativeCapIndexNonempty [Fintype K] (v : R.ActiveVertex) : (Finset.univ : Finset K).Nonempty :=
  ⟨v.val,Finset.mem_univ _⟩

def actualNativeFullLabelMaximum [Fintype K] (v : R.ActiveVertex) (w : K→ℝ) : ℝ :=
  Finset.univ.sup' (nativeCapIndexNonempty v) w

def actualNativePrimalNeighborSlots (v : R.ActiveVertex) (w : K→ℝ) (j : K) : ℝ := by
  classical
  exact if D.nativePrimalCompanion v j then w j else 0

def actualNativePrimalCompanionMaximum [Fintype K] (v : R.ActiveVertex) (w : K→ℝ) : ℝ :=
  actualNativeFullLabelMaximum v (D.actualNativePrimalNeighborSlots v w)

theorem actual_native_vertex_angle_radial_maxima_are_continuous
    [Fintype K] (v : R.ActiveVertex) :
    Continuous (actualNativeFullLabelMaximum v) ∧ Continuous (D.actualNativePrimalCompanionMaximum v) := by
  classical
  constructor
  · exact Continuous.finset_sup'_apply (nativeCapIndexNonempty v) (fun i _=>continuous_apply i)
  · apply Continuous.finset_sup'_apply (nativeCapIndexNonempty v)
    intro i hi
    by_cases h : D.nativePrimalCompanion v i
    · simpa only [actualNativePrimalNeighborSlots,h,if_true] using (continuous_apply i : Continuous (fun w : K→ℝ=>w i))
    · simpa only [actualNativePrimalNeighborSlots,h,if_false] using (continuous_const : Continuous (fun _ : K→ℝ=>(0:ℝ)))

private theorem nativePrimalCompanion_ne_self (v : R.ActiveVertex) : ¬ D.nativePrimalCompanion v v.val := by
  rintro ⟨e,ep,shape⟩
  obtain ⟨a,b,ab,read⟩ := e.property.2
  have ha : a∈({v.val,v.val}:Set K) := shape ▸ (read.symm ▸ (Or.inl rfl : a∈({a,b}:Set K)))
  have hb : b∈({v.val,v.val}:Set K) := shape ▸ (read.symm ▸ (Or.inr rfl : b∈({a,b}:Set K)))
  exact ab ((ha.elim id id).trans ((hb.elim id id).symm))

private theorem true_wire_equals_its_fixed_vertex_plus_native_companion
    (e : R.RealUnorientedEdge) {i j : K} (shape : e.val={i,j}) (x : X) :
    D.nativeCutWireWeight x e=nativeCutWeight (R:=R) x i+nativeCutWeight (R:=R) x j := by
  let a := (D.vertexStart e).val
  let b := (D.vertexFinish e).val
  have ab : a≠b := fun h=>D.vertexDistinct e (Subtype.ext h)
  have pa : a∈({i,j}:Set K) := shape ▸ ((D.vertexExact e).symm ▸ (Or.inl rfl : a∈({a,b}:Set K)))
  have pb : b∈({i,j}:Set K) := shape ▸ ((D.vertexExact e).symm ▸ (Or.inr rfl : b∈({a,b}:Set K)))
  change nativeCutWeight x a+nativeCutWeight x b=_
  rcases pa with l|l <;> rcases pb with r|r
  · exact (ab (l.trans r.symm)).elim
  · rw [l,r]
  · rw [l,r,add_comm]
  · exact (ab (l.trans r.symm)).elim

private theorem native_wire_endpoints_excluding_the_maximal_label_cannot_reach_three_quarters
    (v : R.ActiveVertex) (x : X) (e : R.RealUnorientedEdge)
    (ma : ∀j,nativeCutWeight (R:=R) x j≤nativeCutWeight (R:=R) x v.val)
    (out : v.val∉e.val) :
    D.nativeCutWireWeight x e<(3:ℝ)/4 := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let w := nativeCutWeight (R:=R) x
  let a := (D.vertexStart e).val
  let b := (D.vertexFinish e).val
  have ab : a≠b := fun h=>D.vertexDistinct e (Subtype.ext h)
  have iv : v.val≠a := fun h=>out (by rw [D.vertexExact e]; exact Or.inl h)
  have jv : v.val≠b := fun h=>out (by rw [D.vertexExact e]; exact Or.inr h)
  have data := nativeCutWeight_data (R:=R) (R.nativeActualSimplexAt x).property.2
  have ps : (∑i∈({v.val,a,b}:Finset K),w i)≤∑i,w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>data.1 j)
  have one : (∑i,w i)=1 := data.2.1
  rw [one,Finset.sum_insert (by simp [iv,jv]),Finset.sum_insert (by simp [ab]),Finset.sum_singleton] at ps
  change w a+w b<(3:ℝ)/4
  linarith only [ps,ma a,ma b]

theorem actual_native_maximal_vertex_high_and_low_tests_use_exactly_its_largest_original_primal_companion
    [Fintype K] (v : R.ActiveVertex) (x : X)
    (ma : ∀j,nativeCutWeight (R:=R) x j≤nativeCutWeight (R:=R) x v.val) :
    let w := nativeCutWeight (R:=R) x
    let h := w v.val+D.actualNativePrimalCompanionMaximum v w
    (x∈D.nativeTreeCutHigh ↔ (3:ℝ)/4≤h) ∧
      (x∈D.nativeTreeCutLow ↔ h≤(3:ℝ)/4) := by
  classical
  intro w h
  let σ := D.actualNativePrimalCompanionMaximum v w
  have dom (j : K) (hj : D.nativePrimalCompanion v j) : w j≤σ := by
    have p := Finset.le_sup' (D.actualNativePrimalNeighborSlots v w) (Finset.mem_univ j)
    simpa only [σ,actualNativePrimalCompanionMaximum,actualNativeFullLabelMaximum,actualNativePrimalNeighborSlots,hj,ite_true] using p
  have σ0 : 0≤σ := by
    have p := Finset.le_sup' (D.actualNativePrimalNeighborSlots v w) (Finset.mem_univ v.val)
    have no := D.nativePrimalCompanion_ne_self v
    simpa only [σ,actualNativePrimalCompanionMaximum,actualNativeFullLabelMaximum,actualNativePrimalNeighborSlots,no,ite_false] using p
  obtain ⟨j,_,jm⟩ := Finset.exists_mem_eq_sup' (nativeCapIndexNonempty v) (D.actualNativePrimalNeighborSlots v w)
  have attained : σ=0∨∃e∈D.primal,D.nativeCutWireWeight x e=w v.val+σ := by
    by_cases jj : D.nativePrimalCompanion v j
    · have js : σ=w j := by simpa only [σ,actualNativePrimalCompanionMaximum,actualNativeFullLabelMaximum,actualNativePrimalNeighborSlots,jj,ite_true] using jm
      obtain ⟨e,ep,eq⟩ := jj
      exact Or.inr ⟨e,ep,(D.true_wire_equals_its_fixed_vertex_plus_native_companion e eq x).trans
        (congrArg (fun y=>w v.val+y) js.symm)⟩
    · exact Or.inl (by simpa only [σ,actualNativePrimalCompanionMaximum,actualNativeFullLabelMaximum,actualNativePrimalNeighborSlots,jj,ite_false] using jm)
  have other (e : R.RealUnorientedEdge) (ep : e∈D.primal) :
      D.nativeCutWireWeight x e<(3:ℝ)/4∨D.nativeCutWireWeight x e≤h := by
    by_cases he : v.val∈e.val
    · have he' : v.val∈({(D.vertexStart e).val,(D.vertexFinish e).val}:Set K) := D.vertexExact e ▸ he
      rcases he' with t|t
      · have sh : e.val={v.val,(D.vertexFinish e).val} := by rw [t,D.vertexExact]
        exact Or.inr (le_of_eq_of_le (D.true_wire_equals_its_fixed_vertex_plus_native_companion e sh x)
          (add_le_add (le_refl (w v.val)) (dom _ ⟨e,ep,sh⟩)))
      · have sh : e.val={v.val,(D.vertexStart e).val} := by rw [t,D.vertexExact]; exact Set.pair_comm _ _
        exact Or.inr (le_of_eq_of_le (D.true_wire_equals_its_fixed_vertex_plus_native_companion e sh x)
          (add_le_add (le_refl (w v.val)) (dom _ ⟨e,ep,sh⟩)))
    · exact Or.inl (D.native_wire_endpoints_excluding_the_maximal_label_cannot_reach_three_quarters v x e ma he)
  have base : w v.val≤h := le_add_of_nonneg_right σ0
  constructor
  · constructor
    · rintro (⟨k,p⟩|⟨e,ep,p⟩)
      · exact p.trans ((ma k).trans base)
      · exact (other e ep).elim (fun h=>(not_le_of_gt h p).elim) (fun h=>p.trans h)
    · intro big
      rcases attained with zero|⟨e,ep,r⟩
      · exact Or.inl ⟨v.val,by change (3:ℝ)/4≤w v.val+σ at big; simpa [zero] using big⟩
      · exact Or.inr ⟨e,ep,r.symm ▸ big⟩
  · constructor
    · intro low
      rcases attained with zero|⟨e,ep,r⟩
      · change w v.val+σ≤_
        rw [zero,add_zero]
        exact low.1 _
      · change w v.val+σ≤_
        rw [←r]
        exact low.2 e ep
    · intro h0
      exact ⟨fun k=>(ma k).trans (base.trans h0),fun e ep=>(other e ep).elim le_of_lt (fun h=>h.trans h0)⟩

private theorem native_label_maximum_scales_with_the_same_nonnegative_radius
    [Fintype K] (v : R.ActiveVertex) (w : K→ℝ) (r : ℝ) (r0 : 0≤r) :
    actualNativeFullLabelMaximum v (fun j=>r*w j)=r*actualNativeFullLabelMaximum v w := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j hj=>mul_le_mul_of_nonneg_left (Finset.le_sup' w hj) r0)
  · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (nativeCapIndexNonempty v) w
    change r*(Finset.univ.sup' (nativeCapIndexNonempty v) w)≤_
    rw [he]
    exact Finset.le_sup' (fun j=>r*w j) hj

theorem actual_native_high_star_radius_reads_membership_and_its_rim_from_the_same_original_barycentric_ray
    [Fintype K] (v : R.ActiveVertex) (z : R.nativeOriginalLink v) (x : X) (r : ℝ)
    (r0 : 0≤r) (r1 : r≤1)
    (read : (R.sameCarrier x).val=(1-r)•actualNativeWireCoordinateUnit v.val+r•(R.sameCarrier z.val).val) :
    let W := (R.sameCarrier z.val).val
    let m := actualNativeFullLabelMaximum v W
    let s := D.actualNativePrimalCompanionMaximum v W
    let cap := actualNativeVertexCapRadius m s
    0<m ∧ 0<cap ∧ cap<1 ∧
    (x∈D.nativeTreeCutHighVertexRoom v ↔ r≤cap) ∧
    (x∈D.nativeTreeCutHighVertexRoom v → (r=cap ↔
      x∈D.nativeTreeCutLow ∨ ∃j≠v.val,nativeCutWeight (R:=R) x j=nativeCutWeight (R:=R) x v.val)) := by
  classical
  intro W m s cap
  let w := nativeCutWeight (R:=R) x
  have Wzero : W v.val=0 := z.property.1
  have wv : w v.val=1-r := by
    change (R.sameCarrier x).val v.val=1-r
    rw [read]
    change (1-r)*actualNativeWireCoordinateUnit v.val v.val+r*(R.sameCarrier z.val).val v.val=1-r
    rw [actualNativeWireCoordinateUnit_self,z.property.1,mul_one,mul_zero,add_zero]
  have other (j : K) (hj : j≠v.val) : w j=r*W j := by
    change (R.sameCarrier x).val j=r*W j
    rw [read]
    simp [actualNativeWireCoordinateUnit_of_ne hj,W]
  have ldata := nativeCutWeight_data (R:=R) (R.nativeActualSimplexAt z.val).property.2
  have m0 : 0<m := by
    by_contra! m0
    have zero (j : K) : W j=0 :=
      le_antisymm ((Finset.le_sup' W (Finset.mem_univ j)).trans m0) (ldata.1 j)
    letI : Finite K := R.labelsFinite
    letI : Fintype K := Fintype.ofFinite K
    have one : (∑ j,W j)=1 := ldata.2.1
    simp [zero] at one
  obtain ⟨cap0,cap1,within,sharp⟩ :=
    actual_native_vertex_cap_has_positive_radius_and_its_exact_closed_and_open_native_tests m0 r0 r1
  have maxTest : (∀j,w j≤w v.val)↔r*m≤1-r := by
    rw [←native_label_maximum_scales_with_the_same_nonnegative_radius v W r r0]
    change (∀j,w j≤w v.val)↔Finset.univ.sup' (nativeCapIndexNonempty v) (fun j=>r*W j)≤1-r
    rw [Finset.sup'_le_iff]
    constructor
    · intro all j _
      by_cases jv : j=v.val
      · rw [jv,Wzero,mul_zero]; linarith only [r1]
      · rw [←other j jv,←wv]
        exact all j
    · intro all j
      by_cases jv : j=v.val
      · rw [jv]
      · rw [other j jv,wv]
        exact all j (Finset.mem_univ _)
  have scaleSlot (j : K) : D.actualNativePrimalNeighborSlots v w j=r*D.actualNativePrimalNeighborSlots v W j := by
    by_cases h : D.nativePrimalCompanion v j
    · have jv : j≠v.val := fun h' => (D.nativePrimalCompanion_ne_self v) (h' ▸ h)
      simp only [actualNativePrimalNeighborSlots,h,if_true,other j jv]
    · simp only [actualNativePrimalNeighborSlots,h,if_false,mul_zero]
  have companion : D.actualNativePrimalCompanionMaximum v w=r*s := by
    unfold actualNativePrimalCompanionMaximum
    rw [show D.actualNativePrimalNeighborSlots v w=(fun j=>r*D.actualNativePrimalNeighborSlots v W j) from funext scaleSlot]
    exact native_label_maximum_scales_with_the_same_nonnegative_radius _ _ _ r0
  have lowHigh (maxAll : ∀j,w j≤w v.val) :
      (x∈D.nativeTreeCutHigh↔r*(1-s)≤1/4) ∧ (x∈D.nativeTreeCutLow↔1/4≤r*(1-s)) := by
    obtain ⟨high,low⟩ := D.actual_native_maximal_vertex_high_and_low_tests_use_exactly_its_largest_original_primal_companion v x maxAll
    change (x∈D.nativeTreeCutHigh↔(3:ℝ)/4≤w v.val+D.actualNativePrimalCompanionMaximum v w) at high
    change (x∈D.nativeTreeCutLow↔w v.val+D.actualNativePrimalCompanionMaximum v w≤(3:ℝ)/4) at low
    rw [wv,companion] at high low
    constructor
    · rw [high]; constructor <;> intro t <;> nlinarith only [t]
    · rw [low]; constructor <;> intro t <;> nlinarith only [t]
  have room : x∈D.nativeTreeCutHighVertexRoom v ↔ r≤cap := by
    constructor
    · rintro ⟨high,maxAll⟩
      exact within.2 ⟨maxTest.1 maxAll,(lowHigh maxAll).1.1 high⟩
    · intro hc
      obtain ⟨ma,hi⟩ := within.1 hc
      exact ⟨(lowHigh (maxTest.2 ma)).1.2 hi,maxTest.2 ma⟩
  refine ⟨m0,cap0,cap1,room,?_⟩
  intro inRoom
  have hc := room.1 inRoom
  have maxAll := inRoom.2
  have hci := within.1 hc
  have test := actual_native_vertex_cap_endpoint_is_exactly_the_old_weight_tie_or_the_original_cut m0 r0 r1 hc
  rw [test,(lowHigh maxAll).2]
  have tie : r*m=1-r ↔ ∃j≠v.val,w j=w v.val := by
    constructor
    · intro eq
      obtain ⟨j,_,jj⟩ := Finset.exists_mem_eq_sup' (nativeCapIndexNonempty v) W
      have jm : m=W j := jj
      have jv : j≠v.val := by
        intro id
        rw [id,Wzero] at jm
        linarith only [m0,jm]
      exact ⟨j,jv,by rw [other j jv,wv,←jm,eq]⟩
    · rintro ⟨j,jv,jbound⟩
      rw [other j jv,wv] at jbound
      have jm : W j≤m := Finset.le_sup' W (Finset.mem_univ _)
      have h := mul_le_mul_of_nonneg_left jm r0
      rw [jbound] at h
      exact le_antisymm hci.1 h
  rw [tie]
  constructor
  · rintro (h|h)
    · exact Or.inr h
    · exact Or.inl h.ge
  · rintro (h|h)
    · exact Or.inr (le_antisymm hci.2 h)
    · exact Or.inl h

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.actual_native_maximal_vertex_high_and_low_tests_use_exactly_its_largest_original_primal_companion
#print axioms ActualNativeAngularTreeCotree.actual_native_high_star_radius_reads_membership_and_its_rim_from_the_same_original_barycentric_ray
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

import C30RSeatSpin.OriginalPhysicalFiniteCompactSupportsGlueOneGenuineGlobalOrientationClass
import integration_tod3.SpinActualSphericalSignCover

/-! On the same original compact support, germs of three-chain fillings of
one genuine relative two-cycle form an affine mod-two local system. Its
actual transition bits are the local orientation coefficients of the
differences of the prescribed fillings. They are gauged off on the
simply connected original support, without a separate triangulation. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

private theorem physicalFillTwo {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀a : ZMod 2,a+a=0 by decide) _

private theorem physicalFillCycleAdd (B : Set X) (n : ℕ) {z w : NativeChain X (n+1)}
    (zc : originalActualRelativeDegreeCycle B n z) (wc : originalActualRelativeDegreeCycle B n w) :
    originalActualRelativeDegreeCycle B n (z+w) := by
  change originalStandardDegreeBoundary X n (z+w)∈_
  rw [map_add]
  exact (originalChainIn B n).add_mem zc wc

private theorem physicalFillCycleSmul (B : Set X) (n : ℕ) (a : ZMod 2) {z : NativeChain X (n+1)}
    (zc : originalActualRelativeDegreeCycle B n z) :
    originalActualRelativeDegreeCycle B n (a • z) := by
  change originalStandardDegreeBoundary X n (a • z)∈_
  rw [map_smul]
  exact (originalChainIn B n).smul_mem a zc

private theorem physicalFillCycleDiff (B : Set X) (n : ℕ) (z : NativeChain X (n+1))
    (i j : NativeChain X (n+2))
    (ic : z+originalStandardDegreeBoundary X (n+1) i∈originalChainIn B (n+1))
    (jc : z+originalStandardDegreeBoundary X (n+1) j∈originalChainIn B (n+1)) :
    originalActualRelativeDegreeCycle B (n+1) (i+j) := by
  let d := originalStandardDegreeBoundary X (n+1)
  have h := (originalChainIn B (n+1)).add_mem ic jc
  change (z+d i)+(z+d j)∈_ at h
  have eq : (z+d i)+(z+d j)=d (i+j) := by
    rw [map_add]
    calc
      _=(z+z)+(d i+d j) := by ac_rfl
      _=_ := by rw [physicalFillTwo,zero_add]
  change d (i+j)∈originalChainIn B (n+1)
  rwa [eq] at h

private def physicalFillOrientationBit (B : Set X) (z : NativeChain X 3) : ZMod 2 :=
  @ite _ (originalActualRelativeDegreeNull B 2 z) (Classical.propDecidable _) 0 1

private theorem physicalFillOrientationBit_pays
    (B : Set X) (G : OriginalRelativeThirdGenerator B) (z W : NativeChain X 3)
    (zc : originalActualRelativeDegreeCycle B 2 z) (Wc : originalActualRelativeDegreeCycle B 2 W)
    (Wne : ¬originalActualRelativeDegreeNull B 2 W) :
    originalActualRelativeDegreeNull B 2 (z+(physicalFillOrientationBit B z) • W) := by
  classical
  by_cases h : originalActualRelativeDegreeNull B 2 z
  · simpa only [physicalFillOrientationBit,if_pos h,zero_smul,add_zero] using h
  · simpa only [physicalFillOrientationBit,if_neg h,one_smul] using
      two_nonbounding_true_relative_three_cycles_agree_on_the_same_one_dimensional_mod_two_orientation_group
        B G z W zc Wc h Wne

private theorem physicalFillOrientationBit_unique
    (B : Set X) (G : OriginalRelativeThirdGenerator B) (z W : NativeChain X 3)
    (zc : originalActualRelativeDegreeCycle B 2 z) (Wc : originalActualRelativeDegreeCycle B 2 W)
    (Wne : ¬originalActualRelativeDegreeNull B 2 W) (v : ZMod 2)
    (pay : originalActualRelativeDegreeNull B 2 (z+v • W)) :
    v=physicalFillOrientationBit B z := by
  let a := physicalFillOrientationBit B z
  have both := same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set B 2 _ _ pay
    (physicalFillOrientationBit_pays B G z W zc Wc Wne)
  change originalActualRelativeDegreeNull B 2 ((z+v • W)+(z+a • W)) at both
  have e : (z+v • W)+(z+a • W)=(v+a) • W := by
    calc
      _=(z+z)+(v • W+a • W) := by ac_rfl
      _=_ := by rw [physicalFillTwo,zero_add,add_smul]
  rw [e] at both
  by_contra ne
  have one : v+a=1 := (show ∀ (r s : ZMod 2), r ≠ s → r + s = 1 by decide) v a ne
  rw [one,one_smul] at both
  exact Wne both

theorem one_genuine_relative_second_cycle_has_compatible_actual_three_fillings_on_true_rooms_of_its_original_simply_connected_support
    [T2Space X] (A : Set X) [LocallyPathConnectedSpace A] [SimplyConnectedSpace A]
    (z : NativeChain X 2) (W : NativeChain X 3)
    (Wo : OriginalPhysicalTopOrientationOn A W)
    (G : ∀p:A,Nonempty (OriginalRelativeThirdGenerator ({p.val}ᶜ : Set X)))
    (fillAt : ∀p:A,originalActualRelativeDegreeNull ({p.val}ᶜ : Set X) 1 z) :
    ∃ (V : A→Set X) (F : A→NativeChain X 3),
      (∀i,IsOpen (V i) ∧ i.val∈V i ∧
        z+originalStandardDegreeBoundary X 2 (F i)∈originalChainIn (V i)ᶜ 2) ∧
      ∀i j p : A,p.val∈V i→p.val∈V j→
        originalActualRelativeDegreeNull ({p.val}ᶜ : Set X) 2 (F i+F j) := by
  classical
  have rooms (p : A) : ∃ (O : Set X) (w : NativeChain X 3),
      IsOpen O ∧ p.val∈O ∧ z+originalStandardDegreeBoundary X 2 w∈originalChainIn Oᶜ 2 := by
    obtain ⟨w,wh⟩:=fillAt p
    obtain ⟨O,oo,po,hold⟩:=
      one_actual_chain_avoiding_an_original_support_already_avoids_a_true_open_neighborhood_of_that_support
        (z+originalStandardDegreeBoundary X 2 w) ({p.val} : Set X) wh
    exact ⟨O,w,oo,po (mem_singleton _),hold⟩
  choose O w room using rooms
  let U (i : A) : Set A := Subtype.val ⁻¹' O i
  have Uo (i : A) : IsOpen (U i) := (room i).1.preimage continuous_subtype_val
  have own (i : A) : i∈U i := (room i).2.1
  let B (p : A) : Set X := ({p.val} : Set X)ᶜ
  let t (i j p : A) : ZMod 2 := physicalFillOrientationBit (B p) (w i+w j)
  have Wc (p : A) : originalActualRelativeDegreeCycle (B p) 2 W :=
    original_chain_inside_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr p.property)) Wo.1
  have Wn (p : A) : ¬originalActualRelativeDegreeNull (B p) 2 W := Wo.2 _ p.property
  have wp (i p : A) (hi : p∈U i) :
      z+originalStandardDegreeBoundary X 2 (w i)∈originalChainIn (B p) 2 := by
    have Q : ({p.val} : Set X)⊆O i := singleton_subset_iff.mpr hi
    exact original_chain_inside_mono (compl_subset_compl.mpr Q) (room i).2.2
  have dc (i j p : A) (hi : p∈U i) (hj : p∈U j) :
      originalActualRelativeDegreeCycle (B p) 2 (w i+w j) :=
    physicalFillCycleDiff (B p) 1 z (w i) (w j) (wp i p hi) (wp j p hj)
  have tPay (i j p : A) (hi : p∈U i) (hj : p∈U j) :
      originalActualRelativeDegreeNull (B p) 2 (w i+w j+(t i j p) • W) :=
    physicalFillOrientationBit_pays (B p) (Classical.choice (G p)) _ W (dc i j p hi hj) (Wc p) (Wn p)
  have tUnique (i j p : A) (hi : p∈U i) (hj : p∈U j) (a : ZMod 2)
      (H : originalActualRelativeDegreeNull (B p) 2 (w i+w j+a • W)) :
      a=t i j p :=
    physicalFillOrientationBit_unique (B p) (Classical.choice (G p)) _ W (dc i j p hi hj) (Wc p) (Wn p) a H
  have tLoc (i j p : A) (hp : p∈U i∩U j) : t i j=ᶠ[𝓝 p](fun _=>t i j p) := by
    let h := w i+w j+(t i j p) • W
    have hc : originalActualRelativeDegreeCycle (B p) 2 h :=
      physicalFillCycleAdd (B p) 2 (dc i j p hp.1 hp.2) (physicalFillCycleSmul (B p) 2 _ (Wc p))
    obtain ⟨V,vo,pv,_,vn⟩:=
      one_actual_relative_class_that_bounds_off_an_original_support_already_bounds_off_one_true_open_neighborhood
        ({p.val} : Set X) 2 h hc (tPay i j p hp.1 hp.2)
    have pv' : p∈(Subtype.val ⁻¹' V : Set A) := pv (mem_singleton _)
    have openP : IsOpen (Subtype.val ⁻¹' V : Set A) := vo.preimage continuous_subtype_val
    filter_upwards [(Uo i).mem_nhds hp.1,(Uo j).mem_nhds hp.2,openP.mem_nhds pv'] with q qi qj qv
    have qsub : ({q.val} : Set X)⊆V := singleton_subset_iff.mpr qv
    exact (tUnique i j q qi qj (t i j p)
      (original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace
        (compl_subset_compl.mpr qsub) 2 h vn)).symm
  have tSelf (i p : A) (_ : p∈U i) : t i i p=0 := by
    have Z : originalActualRelativeDegreeNull (B p) 2 (w i+w i) := by
      rw [physicalFillTwo]
      refine ⟨0,?_⟩
      change (0 : NativeChain X 3)+originalStandardDegreeBoundary X 3 0∈_
      rw [map_zero,add_zero]
      exact (originalChainIn (B p) 3).zero_mem
    simp only [t,physicalFillOrientationBit,if_pos Z]
  have tCocycle (i j k p : A) (pi : p∈U i) (pj : p∈U j) (pk : p∈U k) :
      t i j p+t j k p=t i k p := by
    apply tUnique i k p pi pk
    have h := same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set
      (B p) 2 _ _ (tPay i j p pi pj) (tPay j k p pj pk)
    have eq : (w i+w j+(t i j p) • W)+(w j+w k+(t j k p) • W)=
        w i+w k+(t i j p+t j k p) • W := by
      rw [add_smul]
      calc
        _=(w j+w j)+(w i+w k+((t i j p) • W+(t j k p) • W)) := by ac_rfl
        _=_ := by rw [physicalFillTwo,zero_add]
    rwa [eq] at h
  let P : ActualSignCocycleCover A := ⟨U,Uo,own,t,tLoc,tSelf,tCocycle⟩
  let a₀ : A := Classical.choice (inferInstance : Nonempty A)
  obtain ⟨b,bLoc,bDifference⟩:=actual_spherical_seam_signs_gauge_off P a₀
  have Wroom : ∃ O₀ : Set X,IsOpen O₀ ∧ A⊆O₀ ∧ originalActualRelativeDegreeCycle O₀ᶜ 2 W := by
    exact one_actual_chain_avoiding_an_original_support_already_avoids_a_true_open_neighborhood_of_that_support
      (originalStandardDegreeBoundary X 2 W) A Wo.1
  obtain ⟨O₀,Oo₀,Ao₀,Wroom⟩:=Wroom
  have inside (i : A) : ∃ E : Set X,IsOpen E ∧ i.val∈E ∧ ∀p:A,p.val∈E→b i p=b i i := by
    have H : ∀ᶠ p in 𝓝 i,b i p=b i i := bLoc i i (own i)
    obtain ⟨S,Ssub,So,Si⟩:=mem_nhds_iff.mp H
    obtain ⟨E,Eo,he⟩:=isOpen_induced_iff.mp So
    refine ⟨E,Eo,?_,?_⟩
    · exact (show i∈(Subtype.val ⁻¹' E : Set A) by rwa [he])
    · intro p hp
      exact Ssub (show p∈S by rw [←he]; exact hp)
  choose E Epay using inside
  let V (i : A) := (O i∩O₀)∩E i
  let F (i : A) := w i+(b i i) • W
  refine ⟨V,F,?_,?_⟩
  · intro i
    refine ⟨((room i).1.inter Oo₀).inter (Epay i).1,⟨⟨(room i).2.1,Ao₀ i.property⟩,(Epay i).2.1⟩,?_⟩
    change z+originalStandardDegreeBoundary X 2 (w i+(b i i) • W)∈_
    rw [map_add,map_smul,←add_assoc]
    exact (originalChainIn (V i)ᶜ 2).add_mem
      (original_chain_inside_mono (compl_subset_compl.mpr (fun _ h=>h.1.1)) (room i).2.2)
      ((originalChainIn (V i)ᶜ 2).smul_mem _ (original_chain_inside_mono
        (compl_subset_compl.mpr (fun _ h=>h.1.2)) Wroom))
  · intro i j p hi hj
    have eqi := (Epay i).2.2 p hi.2
    have eqj := (Epay j).2.2 p hj.2
    have bit : b i i+b j j=t i j p := by
      have he := bDifference i j p ⟨hi.1.1,hj.1.1⟩
      change b j p-b i p=t i j p at he
      rw [eqi,eqj] at he
      simpa only [sub_eq_add_neg,(show ∀a : ZMod 2,-a=a by decide),add_comm] using he
    change originalActualRelativeDegreeNull (B p) 2 ((w i+(b i i) • W)+(w j+(b j j) • W))
    have eq : (w i+(b i i) • W)+(w j+(b j j) • W)=w i+w j+(b i i+b j j) • W := by
      rw [add_smul]
      ac_rfl
    rw [eq,bit]
    exact tPay i j p hi.1.1 hj.1.1

#print axioms one_genuine_relative_second_cycle_has_compatible_actual_three_fillings_on_true_rooms_of_its_original_simply_connected_support
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

import integration_tod3.SpinActualEveryOriginalCompactBoundaryProductProducesItsGenuineSignedCrossingChartOnTheConstructedDouble

/-! The positive open half of the constructed double is the original
open section, via the real projection only. Every signed crossing
room reaches its own face by positive normal values at a fixed actual
angle. This supplies the closure used for one-sided field agreement,
without extending either Maxwell field to the copy. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7300000

variable {S Ω : Type*} [TopologicalSpace S] [TopologicalSpace Ω]

def actualSpinGenuineOriginalOpenHalfOfConstructedDouble (b : S→ℝ) :
    Set (ActualSpinCompactHeightDouble b) := {x | 0<actualSpinSignedCompactHeightDouble b x}

def actualSpinGenuineOriginalOpenSectionForBoundaryHeight (b : S→ℝ) : Set S := {x | 0<b x}

def actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection
    (b : S→ℝ) (bc : Continuous b) (b₀ : ∀ x,0≤b x) :
    actualSpinGenuineOriginalOpenHalfOfConstructedDouble b ≃ₜ actualSpinGenuineOriginalOpenSectionForBoundaryHeight b := by
  let P := actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
  let Q := actualSpinGenuineOriginalOpenSectionForBoundaryHeight b
  let π : P→S := fun z=>actualSpinProjectCompactHeightDouble b z.val
  let j : Q→ActualSpinCompactHeightDouble b := fun y=>actualSpinOriginalToCompactHeightDouble b b₀ y.val
  have πp (z : P) : π z∈Q := by
    have h : 0<z.val.val.2 := z.property
    have e : |z.val.val.2|=b z.val.val.1 := z.val.property
    rw [abs_of_pos h] at e
    exact h.trans_le e.le
  have jp (y : Q) : j y∈P := y.property
  let F : P→Q := fun z=>⟨π z,πp z⟩
  let G : Q→P := fun y=>⟨j y,jp y⟩
  have πc : Continuous π :=
    ((actual_spin_the_genuine_compact_face_double_is_closed_and_its_two_exact_projections_are_continuous b bc).2.2).comp continuous_subtype_val
  have jc : Continuous j :=
    (continuous_subtype_val.prodMk (bc.comp continuous_subtype_val)).subtype_mk _
  refine {
    toFun := F
    invFun := G
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := πc.subtype_mk πp
    continuous_invFun := jc.subtype_mk jp }
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have h : 0<x.val.val.2 := x.property
    have e : |x.val.val.2|=b x.val.val.1 := x.val.property
    rw [abs_of_pos h] at e
    exact e.symm
  · intro y
    exact Subtype.ext rfl

theorem actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open
    (b : S→ℝ) : IsOpen (actualSpinGenuineOriginalOpenHalfOfConstructedDouble b) :=
  isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val)

theorem actual_spin_the_same_original_compact_collar_approaches_each_of_its_real_seam_points_from_its_own_positive_open_sheet
    (b : S→ℝ) (V : Set S) (L : ℝ) (Lp : 0<L) (C : V ≃ₜ Ω×Ico (0:ℝ) L)
    (read : ∀ x : V,(C x).2.val=b x.val)
    (x : actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b V)
    (bz : actualSpinSignedCompactHeightDouble b x.val=0) :
    x.val∈closure (actualSpinGenuineOriginalOpenHalfOfConstructedDouble b) := by
  let J := actualSpinTrueSignedCompactDoubleCrossingProduct b V L C read
  let a := (J x).1
  let z := fun n : ℕ=>(L/2)*(1/((n:ℝ)+1))
  have zp (n : ℕ) : 0<z n := by unfold z; positivity
  have ze (n : ℕ) : z n∈Ioo (-L) L := by
    have A : 1/((n:ℝ)+1)≤(1:ℝ) :=
      (div_le_one₀ (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have Q : z n≤L/2 := (mul_le_mul_of_nonneg_left A (half_pos Lp).le).trans_eq (mul_one _)
    exact ⟨(neg_neg_of_pos Lp).trans (zp n),Q.trans_lt (half_lt_self Lp)⟩
  let y := fun n : ℕ=>(a,(⟨z n,ze n⟩ : Ioo (-L) L))
  have jz : (J x).2.val=0 := ((actual_spin_the_true_signed_crossing_chart_reads_the_same_angular_label_and_signed_physical_height_on_every_point
    b V L C read x).2).trans bz
  have zLim : Tendsto z atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ=>(L/2)*(1/((n:ℝ)+1))) atTop (𝓝 ((L/2)*0)))
  have q : Tendsto (fun n : ℕ=>(⟨z n,ze n⟩ : Ioo (-L) L)) atTop (𝓝 (J x).2) :=
    tendsto_subtype_rng.mpr (by simpa only [jz] using zLim)
  have U : Tendsto y atTop (𝓝 (J x)) := by
    have c : Tendsto (fun _ : ℕ=>a) atTop (𝓝 a) := tendsto_const_nhds
    have d : Tendsto y atTop (𝓝 (a,(J x).2)) := c.prodMk_nhds q
    have e : (a,(J x).2)=J x := Prod.mk.eta
    exact e ▸ d
  have lim : Tendsto (fun n=> (J.symm (y n)).val) atTop (𝓝 x.val) := by
    have c : Continuous (fun v : Ω×Ioo (-L) L=>(J.symm v).val) :=
      continuous_subtype_val.comp J.symm.continuous
    have K := c.continuousAt.tendsto.comp U
    change Tendsto (fun n : ℕ=>(J.symm (y n)).val) atTop (𝓝 (J.symm (J x)).val) at K
    rwa [J.symm_apply_apply] at K
  refine isClosed_closure.mem_of_tendsto lim (Eventually.of_forall fun n=>subset_closure ?_)
  have r := (actual_spin_the_true_signed_crossing_chart_reads_the_same_angular_label_and_signed_physical_height_on_every_point
    b V L C read (J.symm (y n))).2
  change (J (J.symm (y n))).2.val=actualSpinSignedCompactHeightDouble b (J.symm (y n)).val at r
  rw [J.apply_symm_apply] at r
  change 0<actualSpinSignedCompactHeightDouble b (J.symm (y n)).val
  rw [←r]
  exact zp n

#print axioms actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection
#print axioms actual_spin_the_same_original_compact_collar_approaches_each_of_its_real_seam_points_from_its_own_positive_open_sheet
end
end EMClassification.Tod3.SpinEnd

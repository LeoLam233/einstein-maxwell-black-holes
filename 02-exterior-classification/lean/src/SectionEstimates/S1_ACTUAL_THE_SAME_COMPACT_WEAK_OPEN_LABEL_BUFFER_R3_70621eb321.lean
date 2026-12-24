import TOD4_TOD5_S1_ACTUAL_THE_CONSTRUCTED_COMPACT_SECTION_HAS_AN_EXACT_FLOW_BAND_WITH_ITS_ORIGINAL_QUOTIENT_AND_CLOCK_R3

namespace EMClassification.Tod4
open Set Function Filter Topology Metric
open scoped Topology
noncomputable section

set_option maxHeartbeats 5200000 in
/-- A genuinely compact weak graph in the original label buffer
has one positive closed band of its own true short verticals.
The same compact band stays in the exact label window used to
take physical DOC limits. The original projection and clock are
read, not chosen again. -/
theorem actualS1_same_compact_section_flow_band_stays_inside_one_given_true_original_open_label_window
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (U B : Set X) (UO : IsOpen U) (BO : IsOpen B)
    (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t) :
    let T := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient T := Quotient.mk T
    ∀ (K : Set (Quotient T)) (_KC : IsCompact K) (Γ : K→U),
      Continuous Γ→(∀ y,p (Γ y)=y.val)→(∀ y,(Γ y).val∈B)→
      ∃ ρ>0,ρ≤r∧
        ∃ F : (Icc (-ρ) ρ : Set ℝ)×K→U,
          IsClosedEmbedding F∧IsCompact (range F)∧
          (∀ z,(F z).val∈B)∧
          (∀ z,(F z).val=φ (z.1.val,(Γ z.2).val))∧
          (∀ z,p (F z)=z.2.val∧τ (F z).val=τ (Γ z.2).val+z.1.val)∧
          ∀ z : U,z∈range F↔∃ y : K,p z=y.val∧τ z.val-τ (Γ y).val∈Icc (-ρ) ρ := by
  intro T p K KC Γ ΓC proj HB
  let J : Set ℝ := Icc (-r) r
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp KC
  let ψ (z : J×K) := φ (z.1.val,(Γ z.2).val)
  have ψC : Continuous ψ := A.joint.comp (continuous_fst.prodMk (ΓC.comp continuous_snd))
  let bad := ψ ⁻¹' (U∩B)ᶜ
  have BC : IsCompact bad := ((UO.inter BO).isClosed_compl.preimage ψC).isCompact
  let times (z : J×K) : ℝ := z.1.val
  have TC : Continuous times := continuous_subtype_val.comp continuous_fst
  have TCl : IsClosed (times '' bad) := (BC.image TC).isClosed
  have free : (0:ℝ)∈(times '' bad)ᶜ := by
    rintro ⟨z,Z,z₀⟩
    change φ (z.1.val,(Γ z.2).val)∉U∩B at Z
    change z.1.val=0 at z₀
    rw [z₀,A.zero _ (Γ z.2).property] at Z
    exact Z ⟨(Γ z.2).property,HB z.2⟩
  obtain ⟨δ,δ₀,far⟩ := Metric.mem_nhds_iff.mp (TCl.isOpen_compl.mem_nhds free)
  let ρ := min (δ/2) r
  have ρ₀ : 0<ρ := lt_min (half_pos δ₀) A.positive
  have ρr : ρ≤r := min_le_right _ _
  have sr (s : (Icc (-ρ) ρ : Set ℝ)) : s.val∈J :=
    ⟨by linarith only [ρr,s.property.1],s.property.2.trans ρr⟩
  let j (s : (Icc (-ρ) ρ : Set ℝ)) : J := ⟨s.val,sr s⟩
  have jC : Continuous j := continuous_subtype_val.subtype_mk _
  have stay (s : (Icc (-ρ) ρ : Set ℝ)) (y : K) : φ (s.val,(Γ y).val)∈U∩B := by
    by_contra no
    have b : (j s,y)∈bad := no
    have inT : s.val∈times '' bad := ⟨(j s,y),b,rfl⟩
    have value : |s.val|≤ρ := abs_le.mpr s.property
    have ib : s.val∈ball (0:ℝ) δ := by
      rw [mem_ball,Real.dist_eq,sub_zero]
      exact value.trans_lt ((min_le_left (δ/2) r).trans_lt (half_lt_self δ₀))
    exact (far ib) inT
  have read : Continuous (fun z : (Icc (-ρ) ρ : Set ℝ)×K=>φ (z.1.val,(Γ z.2).val)) :=
    ψC.comp ((jC.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨F,FE,FC,F₀,F₁,F₂⟩ :=
    actualS1_the_same_true_compact_short_section_defines_the_exact_closed_clock_band_in_its_own_labelled_source
      U φ r A τ clk ρ ρ₀ ρr K KC Γ proj read (fun s y=>(stay s y).1)
  exact ⟨ρ,ρ₀,ρr,F,FE,FC,fun z=>by rw [F₀ z]; exact (stay z.1 z.2).2,F₀,F₁,F₂⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_compact_section_flow_band_stays_inside_one_given_true_original_open_label_window

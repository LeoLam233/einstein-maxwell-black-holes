import INPUT_FOUNDATION
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualAFAnnulus_compactImages
    (H : ClassificationInput (M:=M) (S:=S)) {r B : ℝ} (hr : H.selectedEnd.R₀ < r) :
    let A : Set SpaceModel := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ B}
    IsCompact (H.selectedEnd.cutChart '' A) ∧ IsCompact (H.selectedEnd.ι '' A) ∧
      H.selectedEnd.ι '' A = H.cut.inclusion '' (H.selectedEnd.cutChart '' A) := by
  let A : Set SpaceModel := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ B}
  have hs : A ⊆ {x | H.selectedEnd.R₀ < ‖x‖} := fun _ hx => hr.trans_le hx.1
  have hclosed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hbounded : A ⊆ Metric.closedBall (0 : SpaceModel) B := by
    intro x hx
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2)
  have hA : IsCompact A :=
    (isCompact_closedBall (0 : SpaceModel) B).of_isClosed_subset hclosed hbounded
  refine ⟨hA.image_of_continuousOn (H.selectedEnd.chartSmooth.continuousOn.mono hs),
    hA.image_of_continuousOn (H.selectedEnd.smooth.continuousOn.mono hs),?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨H.selectedEnd.cutChart x,⟨x,hx,rfl⟩,(H.selectedEnd.sameCut (hs hx)).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,(H.selectedEnd.sameCut (hs hx)).trans he⟩

theorem actualCutPath_stays_of_prefix_interior
    {S : Type*} [TopologicalSpace S] {A : Set S} (hA : IsClosed A)
    (γ : ℝ → S) (hγ : Continuous γ) (h0 : γ 0 ∈ interior A)
    (hfinish : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) t, γ s ∈ A) → γ t ∈ interior A) :
    MapsTo γ (Icc (0 : ℝ) 1) A := by
  let E : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∉ A}
  by_cases hn : E.Nonempty
  · let a := sInf E
    have hE : BddBelow E := ⟨0,fun _ ht => ht.1.1⟩
    have hO : IsOpen (γ ⁻¹' interior A) := isOpen_interior.preimage hγ
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO 0 h0
    have hεa : ε ≤ a := le_csInf hn (by
      intro t ht
      by_contra! htε
      have htb : t ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1.1]
        exact htε
      exact ht.2 (interior_subset (hball htb)))
    have hapos : 0 < a := hε.trans_le hεa
    have ha1 : a ≤ 1 := by
      obtain ⟨t,ht⟩ := hn
      exact (csInf_le hE ht).trans ht.1.2
    have hpre : Ico (0 : ℝ) a ⊆ γ ⁻¹' A := by
      intro t ht
      by_contra hnA
      have hbad : t ∈ E := ⟨⟨ht.1,ht.2.le.trans ha1⟩,hnA⟩
      exact (not_lt_of_ge (csInf_le hE hbad)) ht.2
    have hcl := closure_minimal hpre (hA.preimage hγ)
    have haA : γ a ∈ A := by
      apply hcl
      rw [closure_Ico hapos.ne]
      exact ⟨hapos.le,le_rfl⟩
    have haO := hfinish a ⟨hapos.le,ha1⟩ (by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · exact hpre ⟨hs.1,hlt⟩
      · simpa only [heq] using haA)
    obtain ⟨η,hη,hball'⟩ := Metric.isOpen_iff.mp hO a haO
    obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right a hη)
    have hab : a ≤ b := csInf_le hE hb
    have hbb : b ∈ Metric.ball a η := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (sub_lt_iff_lt_add).mpr (by simpa only [add_comm] using hba)
    exact False.elim (hb.2 (interior_subset (hball' hbb)))
  · intro t ht
    by_contra hta
    exact hn ⟨t,ht,hta⟩



theorem ClassificationInput.actualAFAnnulus_strict_mem_interior
    (H : ClassificationInput (M:=M) (S:=S)) {lo hi : ℝ}
    {p : S} (hp : p ∈ H.selectedEnd.site)
    (hp' : ‖H.selectedEnd.cutChartInverse p‖ ∈ Ioo lo hi) :
    p ∈ interior (H.selectedEnd.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi}) := by
  let E := H.selectedEnd
  let O : Set SpaceModel := {u | lo < ‖u‖ ∧ ‖u‖ < hi}
  let P : Set S := E.site ∩ E.cutChartInverse ⁻¹' O
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hP : IsOpen P := E.chartInverseSmooth.continuousOn.isOpen_inter_preimage E.site_open hO
  have hsub : P ⊆ E.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi} := by
    intro x hx
    exact ⟨E.cutChartInverse x,⟨hx.2.1.le,hx.2.2.le⟩,E.chartRight hx.1⟩
  exact interior_maximal hsub hP ⟨hp,hp'⟩

theorem actualRadius_increment_le (r : ℝ → ℝ) {a b D : ℝ} (hab : a < b)
    (hc : ContinuousOn r (Icc a b))
    (hd : DifferentiableOn ℝ r (Ioo a b))
    (hD : ∀ s ∈ Ioo a b, |deriv r s| ≤ D) :
    |r b - r a| ≤ D * (b-a) := by
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope r hab hc hd
  have hpos : 0 < b-a := sub_pos.mpr hab
  have hm := hD c hc'
  rw [he,abs_div,abs_of_pos hpos] at hm
  exact (div_le_iff₀ hpos).mp hm

theorem ClassificationInput.actualAFCutPath_staysAnnulus
    (H : ClassificationInput (M:=M) (S:=S)) (γ : ℝ → S) (hγ : Continuous γ)
    {lo hi D : ℝ} (hlo : H.selectedEnd.R₀ < lo) (hD : 0 ≤ D)
    (hs0 : γ 0 ∈ H.selectedEnd.site)
    (hl : lo < ‖H.selectedEnd.cutChartInverse (γ 0)‖ - D)
    (hh : ‖H.selectedEnd.cutChartInverse (γ 0)‖ + D < hi)
    (hjet : ∀ s ∈ Ioo (0:ℝ) 1,
      γ s ∈ H.selectedEnd.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi} →
      DifferentiableAt ℝ (fun t => ‖H.selectedEnd.cutChartInverse (γ t)‖) s ∧
      |deriv (fun t => ‖H.selectedEnd.cutChartInverse (γ t)‖) s| ≤ D) :
    MapsTo γ (Icc (0:ℝ) 1)
      (H.selectedEnd.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi}) := by
  let _ : T2Space M := H.hausdorff
  let _ : T2Space S := H.cut.embedding.t2Space
  let E := H.selectedEnd
  let A := E.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi}
  let r : ℝ → ℝ := fun t => ‖E.cutChartInverse (γ t)‖
  have hclosed : IsClosed A := (H.actualAFAnnulus_compactImages (B:=hi) hlo).1.isClosed
  have hSite : A ⊆ E.site := by
    rintro _ ⟨u,hu,rfl⟩
    exact E.chartTo (hlo.trans_le hu.1)
  change lo < r 0 - D at hl
  change r 0 + D < hi at hh
  have hz0 : lo < r 0 ∧ r 0 < hi := ⟨by linarith,by linarith⟩
  refine actualCutPath_stays_of_prefix_interior hclosed γ hγ
    (H.actualAFAnnulus_strict_mem_interior hs0 hz0) ?_
  intro t ht hpre
  have htSite : γ t ∈ E.site := hSite (hpre t ⟨ht.1,le_rfl⟩)
  have hT : |r t - r 0| ≤ D := by
    rcases eq_or_lt_of_le ht.1 with h0 | hp
    · rw [←h0,sub_self,abs_zero]
      exact hD
    · have hc : ContinuousOn r (Icc 0 t) :=
        (E.chartInverseSmooth.continuousOn.comp hγ.continuousOn
          (fun s hs => hSite (hpre s hs))).norm
      have hI : ∀ s ∈ Ioo (0:ℝ) t, DifferentiableAt ℝ r s ∧ |deriv r s| ≤ D := by
        intro s hs
        exact hjet s ⟨hs.1,hs.2.trans_le ht.2⟩ (hpre s ⟨hs.1.le,hs.2.le⟩)
      have hm := actualRadius_increment_le (D:=D) r hp hc
        (fun s hs => (hI s hs).1.differentiableWithinAt) (fun s hs => (hI s hs).2)
      have hmul : D*(t-0) ≤ D := by
        rw [sub_zero]
        exact (mul_le_mul_of_nonneg_left ht.2 hD).trans_eq (mul_one D)
      exact hm.trans hmul
  have hbound := abs_le.mp hT
  exact H.actualAFAnnulus_strict_mem_interior htSite ⟨by linarith [hl,hbound.1],by linarith [hh,hbound.2]⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualAFAnnulus_compactImages
#print axioms EMClassification.actualCutPath_stays_of_prefix_interior
#print axioms EMClassification.ClassificationInput.actualAFAnnulus_strict_mem_interior
#print axioms EMClassification.actualRadius_increment_le
#print axioms EMClassification.ClassificationInput.actualAFCutPath_staysAnnulus

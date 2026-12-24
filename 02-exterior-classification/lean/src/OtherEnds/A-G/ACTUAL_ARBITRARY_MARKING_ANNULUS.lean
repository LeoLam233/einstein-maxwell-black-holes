import DOC_ACTUAL_AF_ANNULUS_EXIT_R2
open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actualAFAnnulus_compactImages
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) {r B : ℝ} (hr : E.R₀ < r) :
    let A : Set SpaceModel := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ B}
    IsCompact (E.cutChart '' A) ∧ IsCompact (E.ι '' A) ∧
      E.ι '' A = H.cut.inclusion '' (E.cutChart '' A) := by
  let A : Set SpaceModel := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ B}
  have hs : A ⊆ {x | E.R₀ < ‖x‖} := fun _ hx => hr.trans_le hx.1
  have hclosed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hbounded : A ⊆ Metric.closedBall (0 : SpaceModel) B := by
    intro x hx
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2)
  have hA : IsCompact A :=
    (isCompact_closedBall (0 : SpaceModel) B).of_isClosed_subset hclosed hbounded
  refine ⟨hA.image_of_continuousOn (E.chartSmooth.continuousOn.mono hs),
    hA.image_of_continuousOn (E.smooth.continuousOn.mono hs),?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨E.cutChart x,⟨x,hx,rfl⟩,(E.sameCut (hs hx)).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,(E.sameCut (hs hx)).trans he⟩


theorem ClassificationInput.other_end_actualAFAnnulus_strict_mem_interior
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) {lo hi : ℝ}
    {p : S} (hp : p ∈ E.site)
    (hp' : ‖E.cutChartInverse p‖ ∈ Ioo lo hi) :
    p ∈ interior (E.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi}) := by
  let O : Set SpaceModel := {u | lo < ‖u‖ ∧ ‖u‖ < hi}
  let P : Set S := E.site ∩ E.cutChartInverse ⁻¹' O
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hP : IsOpen P := E.chartInverseSmooth.continuousOn.isOpen_inter_preimage E.site_open hO
  have hsub : P ⊆ E.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi} := by
    intro x hx
    exact ⟨E.cutChartInverse x,⟨hx.2.1.le,hx.2.2.le⟩,E.chartRight hx.1⟩
  exact interior_maximal hsub hP ⟨hp,hp'⟩


theorem ClassificationInput.other_end_actualAFCutPath_staysAnnulus
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) (γ : ℝ → S) (hγ : Continuous γ)
    {lo hi D : ℝ} (hlo : E.R₀ < lo) (hD : 0 ≤ D)
    (hs0 : γ 0 ∈ E.site)
    (hl : lo < ‖E.cutChartInverse (γ 0)‖ - D)
    (hh : ‖E.cutChartInverse (γ 0)‖ + D < hi)
    (hjet : ∀ s ∈ Ioo (0:ℝ) 1,
      γ s ∈ E.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi} →
      DifferentiableAt ℝ (fun t => ‖E.cutChartInverse (γ t)‖) s ∧
      |deriv (fun t => ‖E.cutChartInverse (γ t)‖) s| ≤ D) :
    MapsTo γ (Icc (0:ℝ) 1)
      (E.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi}) := by
  let _ : T2Space M := H.hausdorff
  let _ : T2Space S := H.cut.embedding.t2Space
  let A := E.cutChart '' {u : SpaceModel | lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi}
  let r : ℝ → ℝ := fun t => ‖E.cutChartInverse (γ t)‖
  have hclosed : IsClosed A := (H.other_end_actualAFAnnulus_compactImages E (B:=hi) hlo).1.isClosed
  have hSite : A ⊆ E.site := by
    rintro _ ⟨u,hu,rfl⟩
    exact E.chartTo (hlo.trans_le hu.1)
  change lo < r 0 - D at hl
  change r 0 + D < hi at hh
  have hz0 : lo < r 0 ∧ r 0 < hi := ⟨by linarith,by linarith⟩
  refine actualCutPath_stays_of_prefix_interior hclosed γ hγ
    (H.other_end_actualAFAnnulus_strict_mem_interior E hs0 hz0) ?_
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
  exact H.other_end_actualAFAnnulus_strict_mem_interior E htSite ⟨by linarith [hl,hbound.1],by linarith [hh,hbound.2]⟩


end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actualAFAnnulus_compactImages
#print axioms EMClassification.ClassificationInput.other_end_actualAFAnnulus_strict_mem_interior
#print axioms EMClassification.ClassificationInput.other_end_actualAFCutPath_staysAnnulus

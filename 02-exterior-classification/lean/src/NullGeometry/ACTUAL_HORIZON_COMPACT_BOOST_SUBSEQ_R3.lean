import TOD6_ACTUAL_HORIZON_RECURRENCE_BOOST_ANGLE_R6
import TOD6_HORIZON_BOOST_FRAMES_EVENTUALLY_R4
import TOD6_HORIZON_SIX_SCREEN_COMPACT
import TOD6_HORIZON_NULL_PARAMETER_SCREEN_GRAM

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
/-- Actual Lorentz pairings for one null and two screen directions. -/
def HorizonScreenGram (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (T K U V : SpaceTimeModel) : Prop :=
  B K K = 0 ∧ B K U = 0 ∧ B K V = 0 ∧ B U U = 1 ∧ B V V = 1 ∧
    B U V = 0 ∧ B T K = -1

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Recurrent physical horizon data yield one common compact boost
subsequence, with exact stationary derivative and inverse parameter
relation. The six spatial vectors come from the actual source and
moving target metric, rather than from independent flat models. -/
theorem actual_horizon_compact_boost_subsequence
    {p : M} (hpH : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hr : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p)) :
    let e := extChartAt STModel p
    let w := fun n => e (H.flow.eval (τ n) p)
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∃ lam : ℕ → ℝ, Tendsto lam atTop atTop ∧
    ∃ L : ℕ → SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
    ∃ K U V K' U' V' : ℕ → SpaceTimeModel,
    ∃ k₀ u₀ v₀ k'₀ u'₀ v'₀ T₀ : SpaceTimeModel,
    ∃ T' : ℕ → SpaceTimeModel, Tendsto T' atTop (𝓝 T₀) ∧
      Tendsto K atTop (𝓝 k₀) ∧ Tendsto U atTop (𝓝 u₀) ∧ Tendsto V atTop (𝓝 v₀) ∧
      Tendsto K' atTop (𝓝 k'₀) ∧ Tendsto U' atTop (𝓝 u'₀) ∧ Tendsto V' atTop (𝓝 v'₀) ∧
      ∀ᶠ n in atTop,
        (L n).toContinuousLinearMap = fderiv ℝ (H.stationWrite (τ (σ n)) p p) (e p) ∧
        HorizonScreenGram (chartB (coordTensor H.g p) (e p)) T₀ (K n) (U n) (V n) ∧
        HorizonScreenGram (chartB (coordTensor H.g p) (w (σ n))) (T' n) (K' n) (U' n) (V' n) ∧
        ∀ k a b : ℝ, (L n).symm (k • K' n+a • U' n+b • V' n) =
          ((lam n)⁻¹*k) • K n+a • U n+b • V n := by
  let e := extChartAt STModel p
  let z := e p
  let w := fun n => e (H.flow.eval (τ n) p)
  let G := chartB (coordTensor H.g p)
  obtain ⟨q,L,hQc,hQ,hIso,hγ⟩ := H.actual_horizon_recurrence_boost_angle hpH hpI τ hτ hr
  let B := horizonForgetBilinear (G z)
  let C := fun n => horizonForgetBilinear (G (w n))
  let P := fun i => q i z
  let Q := fun n i => q i (w n)
  let A := fun n => (L n).toLinearEquiv
  let γ := fun n => -C n (Q n 0) (A n (P 0))
  let lam := fun n => γ n + Real.sqrt (γ n ^ 2-1)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hW : Tendsto w atTop (𝓝 z) :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)).tendsto.comp hr
  have hQlim (i : Fin 4) : Tendsto (fun n => Q n i) atTop (𝓝 (P i)) :=
    (hQc i).tendsto.comp hW
  have hMetric : ∀ᶠ n in atTop, (∀ x y, C n x y = C n y x) ∧
      (∀ x y, C n (A n x) (A n y) = B x y) ∧ C n (Q n 0) (Q n 0) = -1 := by
    filter_upwards [hIso,hW.eventually hQ] with n hI hF
    exact ⟨chartB_symm H.g H.lorentz p (w n),hI.2,(hF 0 0).trans (by norm_num [horizonLorentzFrameSign])⟩
  have hDim : Module.finrank ℝ SpaceTimeModel = 4 := finrank_euclideanSpace_fin
  obtain ⟨m,n,u,v,hF⟩ := horizon_boost_frames_eventually hDim B C
    (chartB_symm H.g H.lorentz p z) A P (fun j => Q j 0) hQ.self_of_nhds hMetric hγ
  have hSource : ∀ᶠ j in atTop, B (P 0) (m j)=0 ∧ B (m j) (m j)=1 ∧
      B (P 0) (u j)=0 ∧ B (u j) (u j)=1 ∧ B (P 0) (v j)=0 ∧ B (v j) (v j)=1 := by
    filter_upwards [hF] with j hj
    rcases hj with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩
    exact ⟨h1,h3,h5,h9,h6,h10⟩
  have hTarget : ∀ᶠ j in atTop, C j (Q j 0) (n j)=0 ∧ C j (n j) (n j)=1 ∧
      C j (Q j 0) (A j (u j))=0 ∧ C j (A j (u j)) (A j (u j))=1 ∧
      C j (Q j 0) (A j (v j))=0 ∧ C j (A j (v j)) (A j (v j))=1 := by
    filter_upwards [hF] with j hj
    rcases hj with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩
    exact ⟨h2,h4,h12,h16,h13,h17⟩
  obtain ⟨σ,hσ,m₀,u₀,v₀,n₀,U₀,V₀,hm,hu,hv,hn,hU,hV⟩ :=
    horizon_six_screen_vectors_compact hDim B C P Q P hQlim hQ.self_of_nhds
      (hW.eventually hQ) m u v n (fun j => A j (u j)) (fun j => A j (v j)) hSource hTarget
  have hσ' := hσ.tendsto_atTop
  have hLam : Tendsto lam atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [tendsto_atTop.mp hγ r] with j hj
    exact hj.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  refine ⟨σ,hσ,lam ∘ σ,hLam.comp hσ',L ∘ σ,
    (fun j => P 0 + m (σ j)),u ∘ σ,v ∘ σ,(fun j => Q (σ j) 0 + n (σ j)),
    (fun j => A (σ j) (u (σ j))),(fun j => A (σ j) (v (σ j))),
    P 0+m₀,u₀,v₀,P 0+n₀,U₀,V₀,P 0,(fun j => Q (σ j) 0),(hQlim 0).comp hσ',
    tendsto_const_nhds.add hm,hu,hv,((hQlim 0).comp hσ').add hn,hU,hV,?_⟩
  have hT₀ : B (P 0) (P 0) = -1 := (hQ.self_of_nhds 0 0).trans (by norm_num [horizonLorentzFrameSign])
  filter_upwards [hσ'.eventually hIso,hσ'.eventually hF,hσ'.eventually hMetric] with j hI hFj hMj
  rcases hFj with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,hInv⟩
  have hGram := horizon_null_parameter_screen_gram B (chartB_symm H.g H.lorentz p z)
    (P 0) (m (σ j)) (u (σ j)) (v (σ j)) hT₀ h3 h1 h5 h6 h7 h8 h9 h10 h11
  have hGram' := horizon_null_parameter_screen_gram (C (σ j)) hMj.1 (Q (σ j) 0)
    (n (σ j)) (A (σ j) (u (σ j))) (A (σ j) (v (σ j)))
    hMj.2.2 h4 h2 h12 h13 h14 h15 h16 h17 h18
  exact ⟨hI.1,hGram,hGram',hInv⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_compact_boost_subsequence


import RAY_ACTUAL_SHOT_TRACE_R5
import RAY_ACTUAL_GRAM_SCREEN_R2
import RAY_ACTUAL_BEAM_PHASE_JET_R2
import RAY_ACTUAL_PHASE_JET_GERM
import RAY_ACTUAL_SHOT_CORE
import RAY_ACTUAL_GRAM_AREA_MONOTONE
import RAY_ACTUAL_BEAM_PAST_DIRECTION_R2
import RAY_ACTUAL_BEAM_MIXED_R2
import RAY_ACTUAL_LABEL_CURVE_SMOOTH


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

theorem LabelJet.of_tangent (v : SpaceModel) (hv : inner ℝ E.final.val v = 0) :
    E.LabelJet (actualSphereJet E.final v) v :=
  ⟨actualSphereJet_zero E.final v, actualSphereJet_deriv E.final v,
    Filter.Eventually.of_forall (actualSphereJet_mem E.final v hv),hv⟩

variable {E} {k : SpaceTimeModel}
    (J P : SpaceModel →L[ℝ] SpaceTimeModel)

theorem beam_orthonormal_trace_pos
    (hj : ∀ v w, inner ℝ E.final.val v = 0 → inner ℝ E.final.val w = 0 →
      E.UpperTrace E.start k (J v) (P v) (J w) (P w))
    (hk : ∀ v, inner ℝ E.final.val v = 0 →
      H.g (H.coverPoint x0 E.start) k (J v) = 0)
    {v w : SpaceModel} (hv : inner ℝ E.final.val v = 0) (hw : inner ℝ E.final.val w = 0)
    (ha : 0 < H.g (H.coverPoint x0 E.start) (J v) (J v))
    (hd : 0 < H.g (H.coverPoint x0 E.start) (J w) (J w) -
      (H.g (H.coverPoint x0 E.start) (J v) (J w)) *
        (H.g (H.coverPoint x0 E.start) (J v) (J w)) /
        H.g (H.coverPoint x0 E.start) (J v) (J v)) :
    let B : ChartBilinear := H.g (H.coverPoint x0 E.start)
    0 < B (J v) (P v) / B (J v) (J v) +
      (B (J w) (P w) - (B (J v) (J w) / B (J v) (J v)) * (B (J w) (P v) + B (J v) (P w)) +
        (B (J v) (J w) / B (J v) (J v))^2 * B (J v) (P v)) /
        (B (J w) (J w) - B (J v) (J w) * B (J v) (J w) / B (J v) (J v)) := by
  let B : ChartBilinear := H.g (H.coverPoint x0 E.start)
  let s := (Real.sqrt (B (J v) (J v)))⁻¹
  let t := (Real.sqrt (B (J w) (J w) - B (J v) (J w) * B (J v) (J w) / B (J v) (J v)))⁻¹
  let c := B (J v) (J w) / B (J v) (J v)
  let a := s • v
  let b := t • (w-c • v)
  have ht₁ : inner ℝ E.final.val a = 0 := by
    simp only [a,real_inner_smul_right,hv,mul_zero]
  have ht₂ : inner ℝ E.final.val b = 0 := by
    simp only [b,inner_sub_right,real_inner_smul_right,hw,hv,mul_zero,sub_zero]
  have hsym : ∀ u z, B u z = B z u := actualMetric_symmetry H.g H.lorentz _
  have he : 0 < B (J w) (J w) - B (J v) (J w) * B (J v) (J w) / B (J v) (J v) :=
    hd
  have hs := gramScreen_normalize B (hsym (J w) (J v)) (hk v hv) (hk w hw) ha he
  have hJ : J a = gramScreenFst B (J v) := by
    change J (s • v) = _
    rw [map_smul]; rfl
  have hK : J b = gramScreenSnd B (J v) (J w) := by
    change J (t • (w-c • v)) = _
    rw [map_smul,map_sub,map_smul]; rfl
  have hQ : P b = gramScreenSndJet B (J v) (J w) (P v) (P w) := by
    change P (t • (w-c • v)) = _
    rw [map_smul,map_sub,map_smul]; rfl
  have hP : P a = s • P v := by change P (s • v) = _; rw [map_smul]
  have ht : LightScreen B k (J a) (J b) := by
    rwa [hJ,hK]
  have hpos := start_trace (hj a b ht₁ ht₂) ht
  rw [hJ,hK,hP,hQ] at hpos
  exact lt_of_lt_of_eq hpos (gramScreen_trace B (J v) (J w) (P v) (P w) hsym ha he)

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.LabelJet.of_tangent
#print axioms EMClassification.ClassificationInput.ActualSphereRay.beam_orthonormal_trace_pos



open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x0 hR}
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
    {p : M} {F : ℝ × SpaceModel → GeodesicState}

/-- Identifies the screen and covariant label derivatives of a C²
written beam with the particular jet used in the original index test. -/
theorem beam_tangent_agreement (hF : DifferentiableAt ℝ F (s,E.final.val))
    (hp : H.coverPoint x0 E.start ∈ (extChartAt STModel p).source)
    (hval : F (s,E.final.val) = phaseIn p (H.coverPoint x0 E.start,k))
    (heq : ∀ᶠ a in 𝓝 E.final.val, a ∈ ActualEndUnitSphere →
      phaseOut p (F (s,a)) = f a)
    {c : ℝ → SpaceModel} {v : SpaceModel} (hc : E.LabelJet c v) :
    H.PhaseJet (H.coverPoint x0 E.start,k) (beamPositionCLM p F (s,E.final.val) v)
      (H.beamCovCLM p F (s,E.final.val) v) (f ∘ c) := by
  have hp' : (F (s,E.final.val)).1 ∈ (extChartAt STModel p).target := by
    rw [hval]
    exact (extChartAt STModel p).map_source hp
  have h := H.beamPhaseJet hF hp' hc.diff hc.zero
  have hz : phaseOut p (F (s,E.final.val)) = (H.coverPoint x0 E.start,k) := by
    rw [hval,phaseOut_in _ hp]
  rw [hz] at h
  apply h.congr
  have ht : Tendsto c (𝓝 0) (𝓝 E.final.val) := hc.zero ▸ hc.diff.continuousAt.tendsto
  filter_upwards [ht.eventually heq,hc.unit] with u hu hm
  exact (hu hm).symm

theorem Shot.beam_trace_identified (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (hF : DifferentiableAt ℝ F (s,E.final.val))
    (hp : H.coverPoint x0 E.start ∈ (extChartAt STModel p).source)
    (hval : F (s,E.final.val) = phaseIn p (H.coverPoint x0 E.start,k))
    (heq : ∀ᶠ a in 𝓝 E.final.val, a ∈ ActualEndUnitSphere →
      phaseOut p (F (s,a)) = f a)
    {c d : ℝ → SpaceModel} {v w : SpaceModel} (hc : E.LabelJet c v) (hd : E.LabelJet d w) :
    let J := beamPositionCLM p F (s,E.final.val)
    let P := H.beamCovCLM p F (s,E.final.val)
    H.g (H.coverPoint x0 E.start) k (J v) = 0 ∧
    H.g (H.coverPoint x0 E.start) k (J w) = 0 ∧
    E.UpperTrace E.start k (J v) (P v) (J w) (P w) := by
  have hv := beam_tangent_agreement hF hp hval heq hc
  have hw := beam_tangent_agreement hF hp hval heq hd
  obtain ⟨J,P,K,Q,hj,hk,ht⟩ := h.trace hs Relation.ReflTransGen.refl hc hd
  obtain ⟨hJ,hP⟩ := hj.1.unique hv
  obtain ⟨hK,hQ⟩ := hk.1.unique hw
  rw [hJ,hP,hK,hQ] at ht
  exact ⟨hJ ▸ hj.2.1,hK ▸ hk.2.1,ht⟩

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.beam_tangent_agreement
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.beam_trace_identified


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R}
    {E : H.ActualSphereRay x0 hR} {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.tangent_nonzero (h : E.Shot x s k f) : k ≠ 0 := by
  obtain ⟨y,L,hy,r,hr,hk⟩ := h.front
  have h₀ : (show SpaceTimeModel from L.k0) ≠ 0 := by
    intro hzero
    have hread : chartForward L.D.center (H.coverPoint x0 x) L.k0 = L.v0 :=
      congrArg Prod.snd L.srcPhase_eq
    change L.k0 = 0 at hzero
    rw [hzero,map_zero] at hread
    exact L.causal.nonzero hread.symm
  intro hh
  have he := congrArg (fun z : SpaceTimeModel => r⁻¹ • z) hh
  rw [hk,inv_smul_smul₀ hr.ne',smul_zero] at he
  exact h₀ he

theorem Shot.null_at (h : E.Shot x s k f) (hx : H.coverReach x0 E.start x) :
    H.g (H.coverPoint x0 x) k k = 0 := by
  obtain ⟨y,L,hy,r,hr,hk⟩ := h.front
  have hn := L.null_of_achronal (E.no_strict_link hx hy)
  let B : ChartBilinear := H.g (H.coverPoint x0 x)
  change B k k = 0
  let u : SpaceTimeModel := L.k0
  change k = r • u at hk
  have hB : B u u = 0 := L.k0_sq.trans hn
  simp only [hk,map_smul,smul_apply,hB,smul_zero]

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.tangent_nonzero
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.null_at


namespace EMClassification

theorem rayGramDet_pos_first {a b d : ℝ} (ha : 0 ≤ a)
    (hD : 0 < rayGramDet a b d) : 0 < a := by
  refine lt_of_le_of_ne ha ?_
  intro hn
  rw [← hn,rayGramDet,zero_mul,zero_sub] at hD
  exact (not_lt_of_ge (mul_self_nonneg b)) (neg_pos.mp hD)

theorem rayGramDet_pos_schur {a b d : ℝ} (ha : 0 < a)
    (hD : 0 < rayGramDet a b d) : 0 < d-b*b/a := by
  rw [sub_pos, div_lt_iff₀ ha]
  unfold rayGramDet at hD
  nlinarith only [hD]

theorem rayGramDet_reverse_rate_neg {a b d x y z w : ℝ}
    (ha : 0 ≤ a) (hD : 0 < rayGramDet a b d)
    (htr : 0 < x/a + (w-(b/a)*(y+z)+(b/a)^2*x)/(d-b*b/a)) :
    -(2 * (d*x-b*(y+z)+a*w)) < 0 := by
  have ha' := rayGramDet_pos_first ha hD
  have he := rayGramDet_pos_schur ha' hD
  rw [← rayGramDet_orthonormal_trace ha'.ne' he.ne']
  exact neg_neg_of_pos (mul_pos (by norm_num) (mul_pos hD htr))

end EMClassification

#print axioms EMClassification.rayGramDet_pos_first
#print axioms EMClassification.rayGramDet_pos_schur
#print axioms EMClassification.rayGramDet_reverse_rate_neg


open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem beam_mixed_from_flight {p : M} {s : ℝ}
    {F : ℝ × ℝ → GeodesicState} {V : ℝ → M × SpaceTimeModel}
    (hs : 0 < s) (hF : ContDiffAt ℝ (1+1) F (s,0))
    (hf : ∀ᶠ b in 𝓝 (s,(0:ℝ)), (F b).1 ∈ (extChartAt STModel p).target ∧
      H.Flight b.1 (phaseOut p (F b)) (V b.2)) :
    HasDerivAt (fun t => (F (t,0)).1) (-(F (s,0)).2) s ∧
    HasDerivAt (fun t => fderiv ℝ (Prod.fst ∘ F) (t,0) (0,1))
      (-((fderiv ℝ F (s,0)) (0,1)).2) s := by
  have hc : Tendsto (fun u : ℝ => (s,u)) (𝓝 0) (𝓝 (s,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hnear := hF.eventually (by simp)
  have hd : ∀ᶠ u in 𝓝 (0:ℝ), DifferentiableAt ℝ F (s,u) :=
    (hc.eventually hnear).mono (fun u hu => hu.differentiableAt (by decide))
  have hdir := beam_written_past_direction hs hf hd
  have ht : HasDerivAt (fun t : ℝ => (t,0)) ((1:ℝ),(0:ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  have hu : HasDerivAt (fun u : ℝ => (s,u)) ((0:ℝ),(1:ℝ)) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' 0)
  have htime :=
    (hF.fst.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq s ht rfl
  have hlabel := ((hF.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu rfl).snd
  change HasDerivAt (fun t => (F (t,0)).1) (fderiv ℝ (Prod.fst ∘ F) (s,0) (1,0)) s at htime
  rw [hdir.self_of_nhds] at htime
  exact ⟨htime,reverse_beam_mixed hF.fst hlabel hdir⟩

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.beam_mixed_from_flight



open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem beam_sphere_label_time_jet {p : M} {s : ℝ}
    {F : ℝ × SpaceModel → GeodesicState} {V : SpaceModel → M × SpaceTimeModel}
    (a : ActualEndUnitSphere) (v : SpaceModel) (hv : inner ℝ a.val v = 0)
    (hs : 0 < s) (hF : ContDiffAt ℝ (1+1) F (s,a.val))
    (hf : ∀ᶠ b in 𝓝 (s,a.val), b.2 ∈ ActualEndUnitSphere →
      (F b).1 ∈ (extChartAt STModel p).target ∧
      H.Flight b.1 (phaseOut p (F b)) (V b.2)) :
    HasDerivAt (fun t => (F (t,a.val)).1) (-(F (s,a.val)).2) s ∧
    HasDerivAt (fun t => ((fderiv ℝ F (t,a.val)) (0,v)).1)
      (-((fderiv ℝ F (s,a.val)) (0,v)).2) s := by
  let c := actualSphereJet a v
  let W := fun b : ℝ × ℝ => (b.1,c b.2)
  let Z := F ∘ W
  have hc₀ : c 0 = a.val := actualSphereJet_zero _ _
  have hW₀ : W (s,0) = (s,a.val) := Prod.ext rfl hc₀
  have hc : ContDiffAt ℝ (1+1) c (0:ℝ) := (actualSphereJet_smooth a v 0).of_le (by simp)
  have hh : ContDiffAt ℝ (1+1) (c ∘ (Prod.snd : ℝ × ℝ → ℝ)) (s,0) :=
    hc.comp (s,0) (f:=Prod.snd) contDiffAt_snd
  have hW : ContDiffAt ℝ (1+1) W (s,0) := contDiffAt_fst.prodMk hh
  have hF₀ := hF
  rw [← hW₀] at hF₀
  have hZ := hF₀.comp (s,0) hW
  have hWcont := hW.continuousAt.tendsto
  rw [hW₀] at hWcont
  have hh : ∀ᶠ b in 𝓝 (s,(0:ℝ)), (Z b).1 ∈ (extChartAt STModel p).target ∧
        H.Flight b.1 (phaseOut p (Z b)) ((V ∘ c) b.2) := by
    filter_upwards [hWcont.eventually hf] with b hb
    exact hb (actualSphereJet_mem a v hv b.2)
  obtain ⟨h₁,h₂⟩ := beam_mixed_from_flight hs hZ hh
  have hnear : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ F (t,a.val) := by
    have hT : Tendsto (fun t : ℝ => (t,a.val)) (𝓝 s) (𝓝 (s,a.val)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (hT.eventually (hF.eventually (by simp))).mono (fun _ ht => ht.differentiableAt (by decide))
  have hline (t : ℝ) : HasDerivAt (fun u : ℝ => (t,c u)) ((0:ℝ),v) 0 :=
    (hasDerivAt_const _ _).prodMk (actualSphereJet_deriv a v)
  have hread (t : ℝ) (ht : DifferentiableAt ℝ F (t,a.val)) :
      (fderiv ℝ Z (t,0)) (0,1) = (fderiv ℝ F (t,a.val)) (0,v) := by
    have he : (fun u => (t,c u)) 0 = (t,a.val) := Prod.ext rfl hc₀
    have hm := ht.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline t) he.symm
    have hZt : DifferentiableAt ℝ Z (t,0) := by
      have hWt : DifferentiableAt ℝ W (t,0) := by
        have hc' : DifferentiableAt ℝ (c ∘ (Prod.snd : ℝ × ℝ → ℝ)) (t,0) :=
          (actualSphereJet_deriv a v).differentiableAt.comp (t,0) (f:=Prod.snd) differentiableAt_snd
        exact differentiableAt_fst.prodMk hc' 
      have hpw : W (t,0) = (t,a.val) := Prod.ext rfl hc₀
      exact (hpw.symm ▸ ht).comp (t,0) hWt
    have hm' := hZt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0:ℝ))) rfl
    exact hm'.unique hm
  refine ⟨?_,?_⟩
  · simpa only [Z,W,comp_apply,hc₀] using h₁
  · rw [hread s (hF.differentiableAt (by decide))] at h₂
    apply h₂.congr_of_eventuallyEq
    filter_upwards [hnear] with t ht
    have hZt : DifferentiableAt ℝ Z (t,0) := by
      have hWt : DifferentiableAt ℝ W (t,0) := by
        have hc' : DifferentiableAt ℝ (c ∘ (Prod.snd : ℝ × ℝ → ℝ)) (t,0) :=
          (actualSphereJet_deriv a v).differentiableAt.comp (t,0) (f:=Prod.snd) differentiableAt_snd
        exact differentiableAt_fst.prodMk hc' 
      have hpw : W (t,0) = (t,a.val) := Prod.ext rfl hc₀
      exact (hpw.symm ▸ ht).comp (t,0) hWt
    have hproj := congrArg (fun L : (ℝ × ℝ) →L[ℝ] SpaceTimeModel => L (0,1))
      hZt.hasFDerivAt.fst.fderiv
    exact (congrArg Prod.fst (hread t ht)).symm.trans hproj.symm

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.beam_sphere_label_time_jet


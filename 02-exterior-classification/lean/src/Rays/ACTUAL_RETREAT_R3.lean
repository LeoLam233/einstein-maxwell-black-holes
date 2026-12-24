import RAY_ACTUAL_PHASE_JET_R2
import RAY_ACTUAL_BACKLEG

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

def phaseScale (r : ℝ) (z : M × SpaceTimeModel) := (z.1,r • z.2)

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem phaseScale_read (p : M) (r : ℝ) (z : M × SpaceTimeModel) :
    phaseIn p (phaseScale r z) = geodesicStateScale r (phaseIn p z) :=
  Prod.ext rfl (map_smul (chartForward p z.1) r z.2)

theorem covVariation_scale (G : Cov2) (r : ℝ) (z w : GeodesicState) :
    covVariation G (geodesicStateScale r z) (geodesicStateScale r w) = r • covVariation G z w := by
  simp only [covVariation,geodesicStateScale_apply,map_smul,smul_apply,smul_add]

variable {H} {p : M} {z : M × SpaceTimeModel} {c : ℝ → M × SpaceTimeModel}
    {J P : SpaceTimeModel}

theorem PhaseJet.rescale (h : H.PhaseJet z J P c) (r : ℝ) :
    H.PhaseJet (phaseScale r z) J (r • P) (phaseScale r ∘ c) := by
  refine ⟨congrArg (phaseScale r) h.val,h.cont,fun p hp => ?_⟩
  obtain ⟨w,hw,hj,hp'⟩ := h.read p hp
  refine ⟨geodesicStateScale r w,?_,hj,?_⟩
  · have he : phaseIn p ∘ (phaseScale r ∘ c) = geodesicStateScale r ∘ (phaseIn p ∘ c) :=
      funext fun _ => phaseScale_read _ _ _
    rw [he]
    exact (geodesicStateScale r).hasFDerivAt.comp_hasDerivAt _ hw
  · rw [phaseScale_read,covVariation_scale,hp']
    exact (map_smul (chartForward p z.1) r P).symm

theorem phaseJet_out {u : ℝ → GeodesicState} {w : GeodesicState}
    (hp : z.1 ∈ (extChartAt STModel p).source)
    (hu : u 0 = phaseIn p z) (hd : HasDerivAt u w 0) :
    ∃ J P, H.PhaseJet z J P (phaseOut p ∘ u) ∧
      w.1 = chartForward p z.1 J ∧
      covVariation (coordTensor H.g p) (phaseIn p z) w = chartForward p z.1 P := by
  let A : SpaceTimeModel →L[ℝ] SpaceTimeModel := chartBackward p z.1
  let v := covVariation (coordTensor H.g p) (phaseIn p z) w
  have hv (a : SpaceTimeModel) : a = chartForward p z.1 (A a) := (chartForward_backward p _ hp _).symm
  have ht : (u 0).1 ∈ (extChartAt STModel p).target := by
    rw [hu]
    exact (extChartAt STModel p).map_source hp
  refine ⟨A w.1,A v,?_,hv _,hv _⟩
  apply phaseJet_of_chart _ _ hp _ (hv _) (hv v)
  · rw [comp_apply,hu,phaseOut_in _ hp]
  · exact ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds ht)).comp (f:=Prod.fst ∘ u) hd.continuousAt.fst
  · apply hd.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.fst.eventually ((isOpen_extChartAt_target p).eventually_mem ht)]
      with t h
    exact phaseIn_out p h

end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

abbrev srcPhase : M × SpaceTimeModel := (H.coverPoint x0 x,L.k0)
abbrev dstPhase : M × SpaceTimeModel := (H.coverPoint x0 y,L.k1)

theorem srcPhase_eq : phaseIn L.D.center L.srcPhase = L.startState :=
  Prod.ext rfl (chartForward_backward L.D.center _ (L.D.at_source L.src) L.v0)

theorem dstPhase_eq : phaseIn L.D.center L.dstPhase = L.stopState :=
  Prod.ext rfl (chartForward_backward L.D.center _ (L.D.at_source L.dst) L.v1)

def retreat := phaseOut L.D.center ∘ L.D.ivp.back ∘ phaseIn L.D.center

theorem retreat_eq : L.retreat L.dstPhase = L.srcPhase := by
  rw [retreat,comp_apply,comp_apply,L.dstPhase_eq,L.back_eq,← L.srcPhase_eq]
  exact phaseOut_in _ (L.D.at_source L.src)

theorem retreat_jet {Y Q : SpaceTimeModel} {c : ℝ → M × SpaceTimeModel}
    (hc : H.PhaseJet L.dstPhase Y Q c)
    (h₁ : H.g (H.coverPoint x0 y) L.k1 Y = 0) (h₂ : H.g (H.coverPoint x0 y) L.k1 Q = 0) :
    ∃ X P j d, H.PhaseJet L.srcPhase X P (L.retreat ∘ c) ∧ L.Jacobi X Y P Q j d := by
  obtain ⟨w,hw,hy,hq⟩ := hc.read L.D.center (L.D.at_source L.dst)
  rw [L.dstPhase_eq] at hq
  let u := L.D.ivp.back ∘ phaseIn L.D.center ∘ c
  have he : (phaseIn L.D.center ∘ c) 0 = L.stopState := by rw [comp_apply,hc.val,L.dstPhase_eq]
  have hu : u 0 = phaseIn L.D.center L.srcPhase := by
    rw [L.srcPhase_eq,← L.back_eq,← he]
    rfl
  have hd := ((L.D.ivp.back_smooth L.reverse_mem).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hw he.symm
  obtain ⟨X,P,hh,hx,hp⟩ := phaseJet_out (H:=H) (z:=L.srcPhase) (p:=L.D.center)
    (L.D.at_source L.src) hu hd
  rw [L.srcPhase_eq] at hp
  obtain ⟨j,d,hj⟩ := L.jacobi_of_back h₁ h₂ hy hq hx hp
  exact ⟨X,P,j,d,hh,hj⟩

theorem Jacobi.source_perp {X Y P Q : SpaceTimeModel} {j d : ℝ → SpaceTimeModel}
    (h : L.Jacobi X Y P Q j d) :
    H.g (H.coverPoint x0 x) L.k0 X = 0 ∧ H.g (H.coverPoint x0 x) L.k0 P = 0 := by
  rw [← L.src_pair_k X,← L.src_pair_k P,← h.test.initial,← h.start,L.bm_symm _ _ (d _)]
  exact ⟨h.test.perp 0 (left_mem_Icc.mpr zero_le_one),h.perp_d 0 (left_mem_Icc.mpr zero_le_one)⟩

end NormalLeg
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.phaseScale_read
#print axioms EMClassification.ClassificationInput.covVariation_scale
#print axioms EMClassification.ClassificationInput.PhaseJet.rescale
#print axioms EMClassification.ClassificationInput.phaseJet_out
#print axioms EMClassification.ClassificationInput.NormalLeg.srcPhase_eq
#print axioms EMClassification.ClassificationInput.NormalLeg.dstPhase_eq
#print axioms EMClassification.ClassificationInput.NormalLeg.retreat_eq
#print axioms EMClassification.ClassificationInput.NormalLeg.retreat_jet
#print axioms EMClassification.ClassificationInput.NormalLeg.Jacobi.source_perp

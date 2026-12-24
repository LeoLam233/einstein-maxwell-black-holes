import RAY_ACTUAL_POSITION_CANONICAL_R2
import RAY_ACTUAL_ZERO_POSITION_R2
import RAY_ACTUAL_EXP_ZERO_VELOCITY
import RAY_ACTUAL_FLIGHT_REFL
import RAY_ACTUAL_BEAM_GRAM_CONTINUOUS_R2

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

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x₀ hR)

theorem zero_position_beam (hs : H.GoodSphere R) :
    ∃ p F, PositionBeamAt H R E.time 0 E.final p F := by
  let p := H.coverPoint x₀ E.finish
  let w := phaseIn p (p,E.endTangent)
  let b₀ : ℝ × SpaceModel := (0,E.final.val)
  let O := (extChartAt STModel p).target
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hw : w.1 ∈ O := (extChartAt STModel p).map_source hp
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p O
    (isOpen_extChartAt_target p) (Subset.refl _) w.1 hw
  let U := E.beamTerminal p
  let C : ℝ × GeodesicState → GeodesicState :=
    fun u => geodesicStateScale (-u.1) u.2
  have hU : ContDiffAt ℝ (1+1) U b₀ := (E.beamTerminal_smooth p hs hp).of_le (by simp)
  have hU₀ : U b₀ = (0,w) := E.beamTerminal_val p hs hp
  have hC : ContDiffAt ℝ (1+1) C (U b₀) :=
    ActualChartIVP.stateScale_joint _ _ contDiffAt_fst.neg contDiffAt_snd
  have hD : C (U b₀) ∈ A.domain := by
    rw [hU₀]
    simpa only [C,neg_zero,geodesicStateScale_apply,zero_smul] using A.domain_mem
  let F : ℝ × SpaceModel → GeodesicState :=
    fun b => (A.reversePosition (U b),0)
  refine ⟨p,F,⟨((A.reversePosition_regular hD).comp b₀ hU).prodMk contDiffAt_const,?_⟩⟩
  have hds := (hC.comp b₀ hU).continuousAt.eventually (A.domain_open.eventually_mem hD)
  have hlabel := E.beamTerminal_eventually_read p hs hp
  filter_upwards [hds,continuousAt_snd.tendsto.eventually hlabel] with b hb hb'
  intro ht ha
  obtain ⟨hsour,hread⟩ := hb' ha
  have hterm := hread b.1
  rcases ht.eq_or_lt with hz | hpos
  · have hz' : b.1 = 0 := hz.symm
    have hv : (U b).1 = 0 := hz'
    have hst : ((U b).2.1,0) ∈ A.domain := by
      change ((U b).2.1, (-(U b).1) • (U b).2.2) ∈ A.domain at hb
      rwa [hv,neg_zero,zero_smul] at hb
    have hG := actualWritten_regularSpray H.g H.g_smooth H.lorentz p (Subset.refl O)
    have hx : (F b).1 = (U b).2.1 := by
      change A.exp (C (U b)) = _
      simpa only [C,hv,neg_zero,geodesicStateScale_apply,zero_smul] using A.exp_zero_velocity hG hst
    have hy : (F b).1 = (phaseIn p (H.sphereState E.time R b.2)).1 := hx.trans (congrArg Prod.fst hterm)
    have hV : (F b).1 ∈ O := by
      rw [hy]
      exact (extChartAt STModel p).map_source hsour
    refine ⟨hV,(H.sphereState E.time R b.2).2,?_⟩
    have hpoint : (phaseOut p (F b)).1 = (H.sphereState E.time R b.2).1 := by
      change (extChartAt STModel p).symm (F b).1 = _
      rw [hy]
      exact (extChartAt STModel p).left_inv hsour
    rw [hpoint,hz']
    exact Flight.refl H _
  · have hg : U b ∈ reverseDomain A := ⟨hpos,hb⟩
    have hFp : (F b).1 = (A.reverseAt (U b)).1 := A.reversePosition_read hb
    obtain ⟨c,harc,h₀,_⟩ := A.reverseAt_arc hg.1 hg.2
    have hV : (F b).1 ∈ O := by
      rw [hFp,← h₀]
      exact (harc 0 (left_mem_Icc.mpr hpos.le)).1
    have hfl := reverseAt_flight (H:=H) A hg (Subset.refl O)
    rw [show (U b).1 = b.1 from rfl,hterm,phaseOut_in p hsour] at hfl
    refine ⟨hV,(phaseOut p (A.reverseAt (U b))).2,?_⟩
    have he : (phaseOut p (F b)).1 = (phaseOut p (A.reverseAt (U b))).1 :=
      congrArg (extChartAt STModel p).symm hFp
    simpa only [he,Prod.eta] using hfl

theorem canonicalPositionGram_continuous_zero (hs : H.GoodSphere R)
    {v w : SpaceModel} (hv : inner ℝ E.final.val v = 0) (hw : inner ℝ E.final.val w = 0) :
    ContinuousWithinAt (fun s => canonicalPositionGram H R E.time s E.final v w) (Ici 0) 0 := by
  obtain ⟨p,F,hF⟩ := E.zero_position_beam hs
  have hp := (hF.flight.self_of_nhds le_rfl E.final.property).1
  exact (beamGram_continuous (H:=H) (v:=v) (w:=w) hF.smooth hp).continuousWithinAt.congr_of_eventuallyEq
    (hF.canonicalGram_germ_nonneg hv hw) (hF.canonicalGram_eq le_rfl hv hw)

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.zero_position_beam
#print axioms EMClassification.ClassificationInput.ActualSphereRay.canonicalPositionGram_continuous_zero

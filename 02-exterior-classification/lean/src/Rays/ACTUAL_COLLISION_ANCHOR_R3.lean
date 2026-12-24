import RAY_ACTUAL_SHORTER_RELATIONS_R3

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
    {E₀ E F : H.ActualSphereRay x0 hR} {s t : ℝ} {k l : SpaceTimeModel}
    {f g : PhaseMap M}

theorem Shot.terminal_tangent_nonzero (h : E.Shot x s k f) : E.endTangent ≠ 0 := by
  induction h with
  | last L hr he =>
    intro hz
    have hh := L.k1_future_pair _ E.end_future_n
    let K : SpaceTimeModel := L.k1
    change K = _ at he
    let B : ChartBilinear := H.g (H.coverPoint x0 E.finish)
    let N : SpaceTimeModel := H.tubeN (E.time,R • E.final.val)
    change B K N < 0 at hh
    have hz' : K = 0 := he.trans (by rw [hz,smul_zero])
    rw [hz',map_zero,zero_apply] at hh
    exact (lt_irrefl (0:ℝ)) hh
  | cons _ _ _ _ ih => exact ih

theorem same_terminal_label_duration
    (hE : E.Shot x s k f) (hF : F.Shot x t l g)
    {y : actualPathClassCover x0} (L : H.NormalLeg x0 y x)
    (hx : H.coverReach x0 E₀.start y)
    (hEstart : H.coverReach x0 E.start x) (hFstart : H.coverReach x0 F.start x)
    (hEt : E.time = E₀.time) (hFt : F.time = E₀.time) (hc : IsClosed (H.closedTube R)) :
    E.final = F.final ∧ s = t := by
  obtain ⟨a,ha,heA⟩ := Shot.matches_incoming (E:=E₀) hE L hx hEt
  obtain ⟨b,hb,hfA⟩ := Shot.matches_incoming (E:=E₀) hF L hx hFt
  let K : SpaceTimeModel := L.k1
  change k = a • K at heA
  change l = b • K at hfA
  let r := b*a⁻¹
  have hr : 0 < r := mul_pos hb (inv_pos.mpr ha)
  have hl : l = r • k := by
    rw [heA,hfA]
    dsimp only [r]
    rw [← smul_smul,inv_smul_smul₀ ha.ne']
  have he := hE.flight.affine_scale hr
  have he0 : phaseScale r (H.coverPoint x0 x,k) = (H.coverPoint x0 x,l) :=
    Prod.ext rfl hl.symm
  rw [he0] at he
  have htE : ¬ s/r < t := by
    intro hlt
    obtain ⟨z,w,hprefix,_,hz₁,hz₂,_,hz₃⟩ :=
      hF.split_lifted ⟨div_nonneg hE.pos.le hr.le,hlt.le⟩
    have hp : H.coverPoint x0 E.finish = H.coverPoint x0 z := congrArg Prod.fst (he.right hprefix)
    have hpr : actualPathClassProjection x0 E.finish = actualPathClassProjection x0 z :=
      Subtype.ext hp
    exact F.no_tube hc (hFstart.trans hz₁) hz₂ (hz₃ hlt) (hpr ▸ E.finish_in_closedTube)
  have htF : ¬ t < s/r := by
    intro hlt
    have hrt : r*t < s := by
      have h' := (lt_div_iff₀ hr).mp hlt
      rwa [mul_comm t r] at h'
    obtain ⟨z,w,hprefix,_,hz₁,hz₂,_,hz₃⟩ :=
      hE.split_lifted ⟨mul_nonneg hr.le hF.pos.le,hrt.le⟩
    have hp := hprefix.affine_scale hr
    have hdiv : (r*t)/r = t := by field_simp [hr.ne']
    rw [he0,hdiv] at hp
    have hpx : H.coverPoint x0 F.finish = H.coverPoint x0 z := congrArg Prod.fst (hF.flight.right hp)
    have hpr : actualPathClassProjection x0 F.finish = actualPathClassProjection x0 z :=
      Subtype.ext hpx
    exact E.no_tube hc (hEstart.trans hz₁) hz₂ (hz₃ hrt) (hpr ▸ F.finish_in_closedTube)
  have ht' : s/r = t := le_antisymm (le_of_not_gt htF) (le_of_not_gt htE)
  rw [ht'] at he
  have heq := he.right hF.flight
  have hfinish : E.finish = F.finish :=
    H.cover_injective x0 (Subtype.ext (congrArg Prod.fst heq))
  have hlabel : E.final = F.final := by
    have h := congrArg (actualPathClassProjection x0) hfinish
    rw [E.finish_proj,F.finish_proj,hFt.trans hEt.symm] at h
    exact terminal_label_injective h
  have hend : F.endTangent = E.endTangent := by
    change H.sphereVel F.time R F.final = H.sphereVel E.time R E.final
    rw [hFt.trans hEt.symm,hlabel]
  have hscale : r • E.endTangent = (1:ℝ) • E.endTangent := by
    calc
      r • E.endTangent = F.endTangent := congrArg Prod.snd heq
      _ = (1:ℝ) • E.endTangent := by rw [one_smul,hend]
  have hR : r = 1 := smul_left_injective ℝ hE.terminal_tangent_nonzero hscale
  exact ⟨hlabel,by simpa only [hR,div_one] using ht'⟩

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.terminal_tangent_nonzero
#print axioms EMClassification.ClassificationInput.ActualSphereRay.same_terminal_label_duration

import C30RSeatEndsOnEveryAttainedOverlapOfACompletedArmTheOriginalMaterialAngleAndTheSameSignedAngularWriterHaveSmoothReciprocalChangesOfCoordinatesOnTheirEntireGermsR2
open Filter Set Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M][T2Space M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
local notation "Ω" => (ℝ×ℝ)
local notation "Z₀" => (ℝ×(ℝ×Ω))

/-- These slices keep the angular label fixed in the ORIGINAL chart.  No
relation of arbitrarily prescribed continuations on the negative half-space
is used.  Consequently, both normal coordinates are registered on overlaps
even though only positive first-coordinate points were a priori material. -/
theorem a_single_signed_writer_recovers_the_full_two_normal_derivative_of_every_other_original_writer_at_every_nearby_material_angle
    (J:ℝ→ℝ×C→M)(κ:ℝ)(y:C)(m:M)(j:Z₀→M)
    (own:ActualPhysicalOverlapWrittenBy J κ y m j):
    let c:=chartAt Ω y
    ∀ᶠ v:C in 𝓝 y,∀(q:M)(k:Z₀→M),ActualPhysicalOverlapWrittenBy J κ v q k→
      let d:=chartAt Ω v
      let F:=fun r:Ω=>j (r.2,r.1,c v);let G:=fun r:Ω=>k (r.2,r.1,d v)
      F 0=q ∧ G 0=q ∧ mfderiv 𝓘(ℝ,Ω) STModel F 0=mfderiv 𝓘(ℝ,Ω) STModel G 0:=by
  classical
  intro c
  obtain ⟨_,⟨O,oo,yin,smoothJ,oldJ⟩,_⟩:=own
  have ct:ContinuousAt (fun v:C=>(((0:ℝ),0,c v):Z₀)) y:=
    continuousAt_const.prodMk (continuousAt_const.prodMk (c.continuousAt (mem_chart_source _ _)))
  have win:∀ᶠ v:C in 𝓝 y,((0:ℝ),0,c v)∈O:=ct.tendsto.eventually (oo.mem_nhds yin)
  filter_upwards [win,c.open_source.mem_nhds (mem_chart_source Ω y)] with v vo vc
  intro q k ownK d F G
  obtain ⟨kq,⟨U,uo,ku,smoothK,oldK⟩,_⟩:=ownK
  let embed:Ω→Ω→Z₀:=fun b r=>(r.2,r.1,b)
  have se(b:Ω):ContDiff ℝ ∞ (embed b):=by dsimp [embed];fun_prop
  have ce(b:Ω):ContMDiffAt 𝓘(ℝ,Ω) 𝓘(ℝ,Z₀) ∞ (embed b) 0:=contMDiffAt_iff_contDiffAt.mpr (se b).contDiffAt
  have df:MDifferentiableAt 𝓘(ℝ,Ω) STModel F 0:=((smoothJ _ vo).2.comp 0 (ce _)).mdifferentiableAt (by decide)
  have dg:MDifferentiableAt 𝓘(ℝ,Ω) STModel G 0:=((smoothK _ ku).2.comp 0 (ce _)).mdifferentiableAt (by decide)
  let half:Set Ω:=(Ioi (0:ℝ)) ×ˢ (univ:Set ℝ)
  have op:IsOpen half:=isOpen_Ioi.prod isOpen_univ
  have cv:Convex ℝ half:=(convex_Ioi (0:ℝ)).prod convex_univ
  have zc:(0:Ω)∈closure half:=by simp [half,closure_prod_eq,closure_Ioi]
  have nonempty:(interior half).Nonempty:=by rw [op.interior_eq];exact ⟨(1,0),by simp [half]⟩
  have unique:UniqueMDiffWithinAt 𝓘(ℝ,Ω) half 0:=uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffWithinAt_convex cv nonempty zc)
  letI :(𝓝[half] (0:Ω)).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp zc
  have sj:∀ᶠ r:Ω in 𝓝 0,embed (c v) r∈O:=(se _).continuous.continuousAt.tendsto.eventually (oo.mem_nhds vo)
  have sk:∀ᶠ r:Ω in 𝓝 0,embed (d v) r∈U:=(se _).continuous.continuousAt.tendsto.eventually (uo.mem_nhds ku)
  have agree:F=ᶠ[𝓝[half] (0:Ω)]G:=by
    filter_upwards [sj.filter_mono nhdsWithin_le_nhds,sk.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin:half∈𝓝[half] (0:Ω))] with r jh kh rh
    have hj:=oldJ (embed (c v) r) jh rh.1
    have hk:=oldK (embed (d v) r) kh rh.1
    change F r=J (κ*r.1*r.2/2) (Real.log r.1/κ,c.symm (c v)) at hj
    change G r=J (κ*r.1*r.2/2) (Real.log r.1/κ,d.symm (d v)) at hk
    rw [c.left_inv vc] at hj
    rw [d.left_inv (mem_chart_source Ω v)] at hk
    exact hj.trans hk.symm
  have fg:F 0=G 0:=tendsto_nhds_unique_of_eventuallyEq df.continuousAt.continuousWithinAt dg.continuousAt.continuousWithinAt agree
  have eq:=agree.mfderivWithin_eq (I:=𝓘(ℝ,Ω)) (I':=STModel) fg
  rw [mfderivWithin_eq_mfderiv unique df,mfderivWithin_eq_mfderiv unique dg] at eq
  exact ⟨fg.trans kq,kq,eq⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_single_signed_writer_recovers_the_full_two_normal_derivative_of_every_other_original_writer_at_every_nearby_material_angle

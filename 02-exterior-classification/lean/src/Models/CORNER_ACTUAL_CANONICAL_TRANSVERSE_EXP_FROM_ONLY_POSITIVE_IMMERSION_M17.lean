import TOD2_CORNER_ACTUAL_SAME_OPEN_IMMERSION_GENERATES_EACH_RAY_GERM_AND_PHASE_M15

/-! For every fixed positive axis coordinate the transverse launch and
ray are actual, even though the limiting zero vertex need not exist
in M.  The physical chart for the proof can change at every time:
the only isometric metric equality is on the positive open set Q.
The value of the total local representative outside O is not read. -/
namespace EMClassification.WedgeEdge
open Set Filter Function GeodesicPath ClassificationInput Topology
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem gnc_actual_true_positive_immersion_identifies_the_canonical_physical_transverse_endpoint
    (H:ClassificationInput (M:=M) (S:=S)) (G:Cov2) (O Q:Set E)
    (op:IsOpen O) (qo:IsOpen Q) (inc:Q⊆O)
    (i:E→M) (si:ContMDiffOn STModel STModel ∞ i O)
    (g:∀x∈O,MetricConnectionAt G x) (reg:RegularWrittenMetric G O)
    (pair:∀z∈Q,∀u v:E,H.g (i z) (mfderiv STModel STModel i z u) (mfderiv STModel STModel i z v)=chartB G z u v)
    {O₀:Set E} {p:E} (A:ActualChartIVP G O₀ p) {u:GeodesicState} (ud:u∈A.domain)
    (launch:u.1∈O) (side:∀t∈Ioc (0:ℝ) 1,(A.unitArc u t).1∈Q) :
    H.actualExpBase (i u.1,mfderiv STModel STModel i u.1 u.2)=i (A.exp u) := by
  let path:=A.unitArc u
  let C:=fun t:ℝ=>((i (path t).1,mfderiv STModel STModel i (path t).1 (path t).2):M×E)
  have atTime (t:ℝ) (ht:t∈Icc (0:ℝ) 1):(path t).1∈O∧(path t).1∈closure Q:=by
    rcases eq_or_lt_of_le ht.1 with e|h
    · subst t
      have Z:(0:ℝ)∈closure (Ioc (0:ℝ) 1):=by
        rw [closure_Ioc (show (0:ℝ)≠1 from zero_ne_one)]
        exact ⟨le_rfl,zero_le_one⟩
      let _ : NeBot (𝓝[Ioc (0:ℝ) 1] (0:ℝ)):=mem_closure_iff_nhdsWithin_neBot.mp Z
      have D:=(A.unitArc_true ud 0 ⟨by norm_num,zero_le_one⟩).2
      exact ⟨(by change (A.unitArc u 0).1∈O;rw [A.unitArc_zero];exact launch),mem_closure_of_tendsto D.continuousAt.fst.continuousWithinAt
        ((show ∀ᶠ s in 𝓝[Ioc (0:ℝ) 1] (0:ℝ),s∈Ioc (0:ℝ) 1 from self_mem_nhdsWithin).mono side)⟩
    · exact ⟨inc (side t ⟨h,ht.2⟩),subset_closure (side t ⟨h,ht.2⟩)⟩
  let ray:ActualTransverseRayInChangingPhysicalCharts H:=
   {G:=G,O:=O₀,p:=p,A:=A,u:=u,available:=ud,physical:=C,
    localRoom:=by
      intro t ht
      obtain ⟨zO,zQ⟩:=atTime t ht
      obtain ⟨V,B,vis,hit,phase⟩:=gnc_actual_transverse_local_immersion_builds_its_own_room_and_actual_phase
        H G O Q op qo inc i si g reg pair (path t).1 zO zQ
      have D:=(A.unitArc_true ud t ⟨(by norm_num:(-1:ℝ)≤0).trans ht.1,ht.2⟩).2
      have near:∀ᶠ s in 𝓝 t,(path s).1∈V:=D.continuousAt.fst (B.openO.mem_nhds vis)
      exact ⟨V,B,vis,hit,near.mono (fun s hs=>(phase (path s) hs).symm)⟩}
  have eq:=congrArg Prod.fst (H.actualExpPhase_eq_of_true_flight (gnc_actual_changing_physical_rooms_give_one_original_unit_flight H ray))
  change H.actualExpBase (i (A.unitArc u 0).1,mfderiv STModel STModel i (A.unitArc u 0).1 (A.unitArc u 0).2)=i (A.unitArc u 1).1 at eq
  rwa [A.unitArc_zero,A.unitArc_one ud] at eq
end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_true_positive_immersion_identifies_the_canonical_physical_transverse_endpoint

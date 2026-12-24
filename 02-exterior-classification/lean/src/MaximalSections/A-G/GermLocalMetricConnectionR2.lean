import C30RLead14WrittenConnectionR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rTod5_written_christoffel_reads_only_the_actual_open_metric_germ
    {A B : Cov2} {z : SpaceTimeModel} (E : A=ᶠ[𝓝 z] B) (a i j : Ix4) :
    christoffel A z a i j=christoffel B z a i j := by
  have e := E.self_of_nhds
  have d (i j k : Ix4) : chartPartial (fun x=>A x i j) z k=chartPartial (fun x=>B x i j) z k := by
    unfold chartPartial
    have h : (fun x=>A x i j)=ᶠ[𝓝 z] (fun x=>B x i j) :=
      E.mono (fun x X=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) X)
    rw [h.fderiv_eq]
  unfold christoffel
  simp only [e,d]

private theorem c30rTod5_actual_bilinear_and_connection_equal_throughout_the_given_open_metric_germ
    {A B : Cov2} {O : Set SpaceTimeModel} (E : EqOn A B O) (Oo : IsOpen O)
    {z : SpaceTimeModel} (Z : z∈O) :
    chartB A=ᶠ[𝓝 z] chartB B ∧ chartGamma A=ᶠ[𝓝 z] chartGamma B := by
  have near := Oo.eventually_mem Z
  refine ⟨near.mono (fun x X=>by unfold chartB; rw [E X]),near.mono ?_⟩
  intro x X
  have Er : A=ᶠ[𝓝 x] B := (Oo.eventually_mem X).mono (fun p P=>E P)
  unfold chartGamma
  simp only [c30rTod5_written_christoffel_reads_only_the_actual_open_metric_germ Er]

set_option maxHeartbeats 0 in
/-- Symmetry of the coefficient functions is needed only on the
genuine original chart. The connection, its differentiability, and
the geodesic spray are computed from those literal coefficients on
that same open chart. The auxiliary symmetric extension is used
only to invoke the global-coordinate calculation, then removed at
the level of the entire physical germ. -/
theorem c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric
    (G : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (S : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (D : ∀ y∈O,(G y).det≠0) (sym : ∀ y∈O,(G y).transpose=G y) :
    RegularWrittenMetric G O ∧ RegularSpray G O ∧
      ∀ z∈O,MetricConnectionAt G z := by
  classical
  let A : Cov2 := fun z=>if z∈O then G z else 1
  have eo : EqOn A G O := fun z Z=>if_pos Z
  have asy (z : SpaceTimeModel) (i j : Ix4) : A z i j=A z j i := by
    by_cases Z : z∈O
    · rw [eo Z]
      exact congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M j i) (sym z Z)
    · unfold A
      rw [if_neg Z]
      simp only [Matrix.one_apply,eq_comm]
  obtain ⟨reg,spray,conn⟩ := c30rLead14_written_actual_connections_and_spray A O Oo
    (fun i j=>(S i j).congr (fun z Z=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) (eo Z)))
    (fun z Z=>by rw [eo Z]; exact D z Z) asy
  have co (z : SpaceTimeModel) (Z : z∈O) : MetricConnectionAt G z := by
    have H := conn z Z
    obtain ⟨B,C⟩ := c30rTod5_actual_bilinear_and_connection_equal_throughout_the_given_open_metric_germ eo Oo Z
    have b0 := B.self_of_nhds
    have c0 := C.self_of_nhds
    refine ⟨H.B.congr_of_eventuallyEq B.symm,H.Γ.congr_of_eventuallyEq C.symm,?_,?_,?_⟩
    · simpa only [b0] using H.symm
    · simpa only [c0] using H.torsion
    · filter_upwards [H.compat,Oo.eventually_mem Z] with y Y K
      obtain ⟨B',C'⟩ :=
        c30rTod5_actual_bilinear_and_connection_equal_throughout_the_given_open_metric_germ eo Oo K
      intro d u v
      rw [←B'.fderiv_eq,←B'.self_of_nhds,←C'.self_of_nhds]
      exact Y d u v
  refine ⟨fun z Z=>⟨fun i j=>((S i j).contDiffAt (Oo.mem_nhds Z)).differentiableAt (by simp),
    D z Z,(co z Z).symm⟩,?_,co⟩
  intro z Z
  apply (spray z Z).congr_of_eventuallyEq
  have Q : ∀ᶠ x : GeodesicState in 𝓝 z,x.1∈O := (Oo.preimage continuous_fst).eventually_mem Z
  filter_upwards [Q] with x X
  have N : A=ᶠ[𝓝 x.1] G := (Oo.eventually_mem X).mono (fun y Y=>eo Y)
  unfold geodesicField
  simp only [c30rTod5_written_christoffel_reads_only_the_actual_open_metric_germ N]

theorem c30rTod5_the_real_native_open_physical_lorentz_chart_has_its_own_local_geodesic_cone
    (G : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (S : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (D : ∀ y∈O,(G y).det≠0) (sym : ∀ y∈O,(G y).transpose=G y)
    (F : ∀ y∈O,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G y a b=graphMinkowskiPair (J a) (J b))
    (V : SpaceTimeModel→SpaceTimeModel) (VC : ContinuousOn V O)
    (VT : ∀ y∈O,chartB G y (V y) (V y)<0) :
    ChartCone G O V ∧ (∀ x∈O,MetricConnectionAt G x) := by
  obtain ⟨m,s,c⟩ := c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric G O Oo S D sym
  refine ⟨⟨m,s,VC,VT,?_⟩,c⟩
  intro y Y k v k0 C P
  obtain ⟨J,E⟩ := F y Y
  rw [E] at C P ⊢
  have n : J k≠0 := fun eq=>k0 (J.injective (eq.trans J.map_zero.symm))
  exact c30rLead14_minkowski_causal_perp_written (J k) (J v) n C P

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric
#print axioms EMClassification.Tod4.c30rTod5_the_real_native_open_physical_lorentz_chart_has_its_own_local_geodesic_cone

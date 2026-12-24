import TOD2_REALIZATION_ACTUAL_ORIGINAL_CAUSAL_CLOCK_WORD_PRODUCTION_R4
import TOD2_REALIZATION_MP_ACTUAL_TRUE_CLOCK_DERIVATIVE_BUDGET_R4

/-! Integrate the finite list of genuine physical observables of the
same causal piece against its own time function. No interval is re-
parametrized in this step. Both true model product metrics have these
finite observables (four MP slots, and t,r plus the three KN sphere slots). -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M]
variable {n:ℕ}

theorem actual_physical_clock_geometry_from_real_observable_derivatives
    (g:MetricField M) (V:(x:M)→TVec x) (D:Set M) (T:M→ℝ) (J:Fin n→M→ℝ) (K:ℝ)
    (TC:Continuous T) (JC:∀i,Continuous (J i))
    (Geom:∀x y:D,dist x y≤‖fun i=>J i y-J i x‖)
    (Rates:∀ c:ℝ→M, MapsTo c (Icc (0:ℝ) 1) D→
      (∀s∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel c s∧FutureCausal g V (c s) (velocity c s))→
      ∃ dT:ℝ→ℝ,∃ dJ:Fin n→ℝ→ℝ,∀s∈Ioo (0:ℝ) 1,
      HasDerivAt (T∘c) (dT s) s∧0<dT s∧
      ∀i,HasDerivAt (J i∘c) (dJ i s) s∧|dJ i s|≤K*dT s)
    (K0:0≤K) :
    ActualPhysicalClockGeometry g V D (T∘Subtype.val) K := by
  intro c m C H
  let p : Icc (0:ℝ) 1→D:=fun s=>⟨c s.val,m s.property⟩
  let T₁:=T∘c
  have tc : ContinuousOn T₁ (Icc (0:ℝ) 1) := TC.comp_continuousOn C
  obtain ⟨dT,dJ,E⟩:=Rates c m H
  have st : StrictMonoOn T₁ (Icc (0:ℝ) 1) :=
    actual_physical_piece_clock_strictMonoOn T₁ dT tc (fun s S=>⟨(E s S).1,(E s S).2.1⟩)
  change Continuous (T₁∘Subtype.val)∧StrictMono (T₁∘Subtype.val)∧_
  refine ⟨continuousOn_iff_continuous_domRestrict.mp tc,fun s t h=>st s.property t.property h,?_⟩
  intro s t h
  have h' : s.val≤t.val := h
  have sub : Icc s.val t.val⊆Icc (0:ℝ) 1 := Icc_subset_Icc s.property.1 t.property.2
  have so : Ioo s.val t.val⊆Ioo (0:ℝ) 1 := fun u U=>
    ⟨s.property.1.trans_lt U.1,U.2.trans_le t.property.2⟩
  have mT : T₁ s.val≤T₁ t.val := st.monotoneOn s.property t.property h'
  have cap : 0≤K*(T₁ t.val-T₁ s.val) := mul_nonneg K0 (sub_nonneg.mpr mT)
  change dist (p s) (p t)≤K*(T₁ t.val-T₁ s.val)
  apply (Geom (p s) (p t)).trans
  apply (pi_norm_le_iff_of_nonneg cap).2
  intro i
  have Ci : ContinuousOn (J i∘c) (Icc (0:ℝ) 1) := (JC i).comp_continuousOn C
  change ‖J i (c t.val)-J i (c s.val)‖≤K*(T₁ t.val-T₁ s.val)
  simpa only [Real.norm_eq_abs,Function.comp_apply] using
    norm_MP_actual_scalar_clock_derivative_budget (J i∘c) T₁ (dJ i) dT s.val t.val K
      (Ci.mono sub) (tc.mono sub) (fun u U=>((E u (so U)).2.2 i).1)
      (fun u U=>(E u (so U)).1) (fun u U=>((E u (so U)).2.2 i).2) h'

end
end EMClassification
#print axioms EMClassification.actual_physical_clock_geometry_from_real_observable_derivatives

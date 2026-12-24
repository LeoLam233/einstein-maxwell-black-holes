import TOD6_OTHER_END_ACTUAL_THE_GENUINE_COMPACT_ORDINARY_UNIT_FLOW_YIELDS_ONE_BOUNDED_CONTINUOUS_NONAFFINITY_FUNCTION_ON_ITS_MARKED_SET_AND_ITS_PULLBACK_ON_EVERY_COMPLETE_PHYSICAL_NORMALIZED_ORBIT_R2
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_COMPACT_ORDINARY_FUTURE_UNIT_FLOW_PAYS_ITS_OWN_OBSERVER_CLOCK_KAPPA_PRIMITIVE_AND_ENTIRE_PHYSICAL_ORTHONORMAL_FRAME_ON_EACH_OF_ITS_GENERATORS_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_MARKED_SCREEN_PAIR_FIBER_OVER_A_RAW_NULL_PHASE_IS_EXACTLY_THE_INITIAL_DATA_AND_PRESERVED_CONSTRAINTS_OF_THE_OBSERVER_NORMALIZED_FRAME_TRANSPORT_R2
import TOD6_OTHER_END_ACTUAL_THE_REAL_OBSERVER_NORMALIZED_SPACETIME_ORBIT_AND_TWO_ACTUAL_SCREEN_VECTORS_FOLLOW_ONE_SMOOTH_NATIVE_TANGENT_FRAME_EQUATION_READING_KAPPA_FROM_THE_SAME_PHYSICAL_DUAL
import TOD6_OTHER_END_ACTUAL_EVERY_GENUINE_COMPACT_FAMILY_OF_ORIGINAL_NULL_PHASES_CARRIES_THE_ENTIRE_NATIVE_COMPACT_TWO_SCREEN_FRAME_BUNDLE_WITHOUT_A_GLOBAL_TRIVIALIZATION_R5
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- This is the compact frame carrier of the *same* incoming geodesic
and both transported vectors, not an arbitrary compact model.  The single
fixed original fiber carrier works for every time, every starting phase
and every orthonormal frame of its actual screen. -/
theorem ClassificationInput.other_end_actual_the_bounded_compact_clock_and_all_moving_true_screens_are_paid_by_the_same_physical_observer_and_fiber
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(q:M)→TVec q) (B:Set M)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O B)
    (flow:A→ℝ→A) (hFlow:H.OwnsOrdinaryPhysicalFrameFlow A flow) :
    let b:=fun x:A => x.val.raw.1
    let k:=fun x:A => x.val.raw.2
    ∃ (W L:(q:M)→TVec q) (a f:A→ℝ) (C:ℝ),Continuous a ∧ Continuous f ∧ 0<C ∧
      (∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) z) ∧
      (∀ x:A,0<a x ∧ L (b x)=a x • k x ∧ FutureTimelike H.g H.timeDirection (b x) (W (b x)) ∧ |f x|≤C) ∧
      let lam:=fun q:M => -(H.g q (W q))
      let F:=fun x:A => H.originalMarkedTwoScreenFiber (b x) (k x) (W (b x))
      (∀ x:A,∀ j:M,b x∈(extChartAt STModel j).source → H.realOrdinaryKappaRead lam j (b x) (L (b x))=f x) ∧
      IsCompact {z:A×(OriginalHorizonPhase M×OriginalHorizonPhase M) | z.2∈F z.1} ∧
      (∀ x:A,(F x).Nonempty) ∧
      ∀ x:A,∃ ψ:ℝ→ℝ,ψ 0=0 ∧ Surjective ψ ∧ (∀ t:ℝ,HasDerivAt ψ (a (flow x (ψ t))) t) ∧
        let y:=fun s:ℝ => flow x (ψ s)
        let β:=fun s:ℝ => b (y s)
        Continuous β ∧ β 0=b x ∧ range β=range (fun s:ℝ => b (flow x s)) ∧
        ∃ κ P:ℝ→ℝ,Continuous κ ∧ (∀ s:ℝ,κ s=f (y s)) ∧ (∀ s:ℝ,HasDerivAt P (κ s) s) ∧
          ∀ e:Fin 2→TVec (β 0),((⟨(β 0,e 0)⟩,⟨(β 0,e 1)⟩):OriginalHorizonPhase M×OriginalHorizonPhase M)∈F (y 0) →
            ∃ E:Fin 2→ℝ→SpaceTimeModel,(∀ i,E i 0=e i) ∧
              (∀ s:ℝ,((⟨(β s,E 0 s)⟩,⟨(β s,E 1 s)⟩):OriginalHorizonPhase M×OriginalHorizonPhase M)∈F (y s)) ∧
              ∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
                let G:=coordTensor H.g j
                let Q:=horizonFrameWrittenCovector lam j
                let q:=writtenOriginalMarkedFrame β L E j
                HasDerivAt q (originalMarkedFrameField G Q (q s)) s ∧ ContDiffAt ℝ ∞ (originalMarkedFrameField G Q) (q s) ∧
                  κ s= -(horizonGeneratorCovectorDerivative G Q (q s).1.1 (q s).1.2 (q s).1.2) := by
  let _ : T2Space (OriginalHorizonPhase M) := H.original_horizon_phase_t2
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,ha,hFuture,hW,hLam,hScale,hDyn⟩:=hFlow
  let lam:=fun q:M => -(H.g q (W q))
  have hSwap (j:M) (t:A) : H.realOrdinaryKappaRead lam j (b t) (L (b t))=
      H.realOrdinaryKappaRead lam j (b t) (a t • k t) := congrArg (H.realOrdinaryKappaRead lam j (b t)) (hScale t).2.1
  have hAg (t:A) : ∃ ρ:ℝ,∀ j:M,b t∈(extChartAt STModel j).source → ρ=H.realOrdinaryKappaRead lam j (b t) (a t • k t) := by
    obtain ⟨ψ,_,_,_,hβ,hβ₀,_,κ,_,_,_,hRad,_,_⟩:=hDyn t
    let β:=fun s:ℝ => b (flow t (ψ s))
    have hTime:=H.other_end_actual_all_chart_normalized_orbit_rate_equals_its_genuine_observer_diagonal_reading
      β hβ L lam hLam (fun s => (hScale (flow t (ψ s))).2.2.1) κ hRad
    refine ⟨κ 0,?_⟩
    intro j hj
    have hh : β 0∈(extChartAt STModel j).source := (congrArg (fun q:M => q∈(extChartAt STModel j).source) hβ₀).mpr hj
    exact (hTime 0 j hh).trans ((congrArg (fun q:M => H.realOrdinaryKappaRead lam j q (L q)) hβ₀).trans (hSwap j t))
  obtain ⟨f,hf,C,hC,hBound,hRead⟩:=H.other_end_actual_all_actual_diagonal_observer_kappa_readings_of_a_compact_marked_null_family_are_bounded_by_one_number
    (fun t:A => t.val) continuous_subtype_val a ha lam hLam hAg
  have hK (t:A) (j:M) (hj:b t∈(extChartAt STModel j).source) := (hSwap j t).trans (hRead t j hj)
  have hd (x:A) : H.g (b x) (W (b x)) (k x)≠0 := by
    intro hh
    have he : lam (b x) (a x • k x)=1 :=
      (congrArg (lam (b x)) (hScale x).2.1.symm).trans (hScale x).2.2.1
    have hZero : lam (b x) (k x)=0 := by
      change -(H.g (b x) (W (b x)) (k x))=0
      rw [hh,neg_zero]
    have hm:=(lam (b x)).map_smul (a x) (k x)
    change lam (b x) (a x • k x)=a x*lam (b x) (k x) at hm
    rw [hZero,mul_zero] at hm
    exact zero_ne_one (hm.symm.trans he)
  obtain ⟨hComp,hAll⟩:=H.other_end_actual_compact_marked_null_phases_carry_the_complete_physical_two_screen_bundle
    (fun x:A => x.val) continuous_subtype_val W hW (fun x => (hU x.property).2.2.1) hd
  refine ⟨W,L,a,f,C,ha,hf,hC,hW,fun x => ⟨(hScale x).1,(hScale x).2.1,hFuture x,hBound x⟩,hK,hComp,hAll,?_⟩
  intro x
  obtain ⟨ψ,hψ₀,hOnto,hclock,hβ,hβ₀,hRange,κ,P,hκ,hP,hRad,_,hPair⟩:=hDyn x
  let y:=fun s:ℝ => flow x (ψ s)
  let β:=fun s:ℝ => b (y s)
  have hSlot (s:ℝ) (e:Fin 2→TVec (β s)) := H.other_end_actual_full_native_frame_fiber_is_the_real_pair_of_normalized_observer_screen_constraints
    (β s) (k (y s)) (L (β s)) (W (β s)) (a (y s)) (hScale (y s)).1.ne' (hScale (y s)).2.1 e
  have hMatched:=H.other_end_actual_all_chart_normalized_orbit_rate_equals_its_genuine_observer_diagonal_reading
    β hβ L lam hLam (fun s => (hScale (y s)).2.2.1) κ hRad
  have hEq (s:ℝ):κ s=f (y s):=(hMatched s (β s) (mem_extChartAt_source _)).trans (hK (y s) (β s) (mem_extChartAt_source _))
  refine ⟨ψ,hψ₀,hOnto,hclock,hβ,hβ₀,hRange,κ,P,hκ,hEq,hP,?_⟩
  intro e he
  obtain ⟨heC,heG⟩:=(hSlot 0 e).mpr he
  obtain ⟨E,hE,hC,hG,hJet⟩:=H.other_end_actual_owned_all_time_screen_pair_lifts_the_same_physical_generator_to_its_joint_smooth_marked_frame_equation
    β hβ L lam hLam (fun s => (hScale (y s)).2.2.1) κ hRad e (hPair e heC heG)
  refine ⟨E,hE,?_,hJet⟩
  intro s
  exact (hSlot s (fun i => E i s)).mp ⟨fun i => hC i s,fun i j => hG i j s⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_bounded_compact_clock_and_all_moving_true_screens_are_paid_by_the_same_physical_observer_and_fiber

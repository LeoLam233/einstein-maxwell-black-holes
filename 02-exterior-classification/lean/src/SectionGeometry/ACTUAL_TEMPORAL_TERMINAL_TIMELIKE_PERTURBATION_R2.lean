import TOD4_S1_ACTUAL_VERTICAL_ORBIT_COMPACT_NONRETURN_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The endpoint variation for the real local timelike terminal
segment. (\gamma_z(t)=\gamma(t)+t z) preserves launch, moves the
endpoint by exactly z, and keeps the entire original pair of written
position and velocity in a given open timelike set up to endpoints. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

def actualS1TemporalTerminalPair (γ V : ℝ→SpaceTimeModel) :
    ℝ×SpaceTimeModel→SpaceTimeModel×SpaceTimeModel :=
  fun p=>(γ p.1+p.1 • p.2,V p.1+p.2)

theorem actualS1_temporal_terminal_perturbation_preserves_actual_open_cone
    (γ V : ℝ→SpaceTimeModel) (gC : Continuous γ) (VC : Continuous V)
    (O : Set (SpaceTimeModel×SpaceTimeModel)) (Oo : IsOpen O)
    (P : ∀ t∈Icc (0:ℝ) 1,(γ t,V t)∈O)
    (ρ : SpaceTimeModel×SpaceTimeModel→ℝ) (ρC : Continuous ρ)
    (ε : ℝ) (ε0 : 0<ε) :
    ∃ U : Set SpaceTimeModel,IsOpen U ∧ 0∈U ∧
      ∀ z∈U,∀ t∈Icc (0:ℝ) 1,
        actualS1TemporalTerminalPair γ V (t,z)∈O ∧
        |ρ (actualS1TemporalTerminalPair γ V (t,z))-ρ (γ t,V t)|<ε := by
  let P' := actualS1TemporalTerminalPair γ V
  let R : ℝ×SpaceTimeModel→ℝ := fun p=>ρ (P' p)-ρ (γ p.1,V p.1)
  have C : Continuous P' :=
    ((gC.comp continuous_fst).add (continuous_fst.smul continuous_snd)).prodMk
      ((VC.comp continuous_fst).add continuous_snd)
  have CR : Continuous R :=
    (ρC.comp C).sub (ρC.comp ((gC.comp continuous_fst).prodMk (VC.comp continuous_fst)))
  let N := P' ⁻¹' O ∩ {p : ℝ×SpaceTimeModel | |R p|<ε}
  have No : IsOpen N := (Oo.preimage C).inter (isOpen_lt CR.abs continuous_const)
  have S : Icc (0:ℝ) 1 ×ˢ ({(0:SpaceTimeModel)} : Set SpaceTimeModel)⊆N := by
    rintro ⟨t,z⟩ ⟨T,Z⟩
    have Z0 : z=0 := mem_singleton_iff.mp Z
    subst z
    refine ⟨?_,?_⟩
    · change (γ t+t • (0:SpaceTimeModel),V t+0)∈O
      rw [smul_zero,add_zero,add_zero]
      exact P t T
    · change |ρ (γ t+t • (0:SpaceTimeModel),V t+0)-ρ (γ t,V t)|<ε
      rwa [smul_zero,add_zero,add_zero,sub_self,abs_zero]
  obtain ⟨T,U,_,Uo,A,B,TU⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton No S
  refine ⟨U,Uo,B (mem_singleton _),?_⟩
  intro z Z t tZ
  exact TU (show (t,z)∈T×ˢU from ⟨A tZ,Z⟩)

theorem actualS1_temporal_terminal_perturbation_has_true_velocity
    (γ V : ℝ→SpaceTimeModel) (G : ∀ t,HasDerivAt γ (V t) t)
    (z : SpaceTimeModel) :
    (fun t=>γ t+t • z) 0=γ 0 ∧ (fun t=>γ t+t • z) 1=γ 1+z ∧
    ∀ t,HasDerivAt (fun r=>γ r+r • z) (V t+z) t := by
  refine ⟨by simp,by simp,?_⟩
  intro t
  have Z := (hasDerivAt_id t).smul_const z
  change HasDerivAt (fun t : ℝ=>t • z) ((1:ℝ) • z) t at Z
  have Z' : HasDerivAt (fun t : ℝ=>t • z) z t := by simpa only [one_smul] using Z
  change HasDerivAt (γ+(fun t : ℝ=>t • z)) (V t+z) t
  exact (G t).add Z'


/-- The length is continuous under the same path perturbation, by
the same auxiliary speed integrand, rather than by a semicontinuity
assertion for a different family of curves. -/
theorem actualS1_temporal_terminal_perturbation_controls_same_length
    (γ V : ℝ→SpaceTimeModel) (gC : Continuous γ) (VC : Continuous V)
    (O : Set (SpaceTimeModel×SpaceTimeModel)) (Oo : IsOpen O)
    (P : ∀ t∈Icc (0:ℝ) 1,(γ t,V t)∈O)
    (ρ : SpaceTimeModel×SpaceTimeModel→ℝ) (ρC : Continuous ρ)
    (ε : ℝ) (ε0 : 0<ε) :
    ∃ U : Set SpaceTimeModel,IsOpen U ∧ 0∈U ∧
      ∀ z∈U, (∀ t∈Icc (0:ℝ) 1,actualS1TemporalTerminalPair γ V (t,z)∈O) ∧
        |(∫ t in (0:ℝ)..1,ρ (actualS1TemporalTerminalPair γ V (t,z)))-
          (∫ t in (0:ℝ)..1,ρ (γ t,V t))|<ε := by
  obtain ⟨U,Uo,O₀,H⟩ := actualS1_temporal_terminal_perturbation_preserves_actual_open_cone
    γ V gC VC O Oo P ρ ρC (ε/2) (half_pos ε0)
  refine ⟨U,Uo,O₀,?_⟩
  intro z Z
  refine ⟨fun t T=>(H z Z t T).1,?_⟩
  let a := fun t : ℝ=>ρ (actualS1TemporalTerminalPair γ V (t,z))
  let b := fun t : ℝ=>ρ (γ t,V t)
  have aC : Continuous a :=
    ρC.comp ((gC.add (continuous_id.smul continuous_const)).prodMk (VC.add continuous_const))
  have bC : Continuous b := ρC.comp (gC.prodMk VC)
  have Price (t : ℝ) (T : t∈uIoc (0:ℝ) 1) : ‖a t-b t‖≤ε/2 := by
    have T' : t∈Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc T
    simpa only [Real.norm_eq_abs,a,b] using (H z Z t T').2.le
  change |(∫ t in (0:ℝ)..1,a t)-(∫ t in (0:ℝ)..1,b t)|<ε
  rw [←intervalIntegral.integral_sub (aC.intervalIntegrable _ _) (bC.intervalIntegrable _ _),
    ←Real.norm_eq_abs]
  have B : ‖∫ t in (0:ℝ)..1,a t-b t‖≤ε/2 := by
    simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const Price
  exact B.trans_lt (half_lt_self ε0)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_terminal_perturbation_preserves_actual_open_cone
#print axioms EMClassification.Tod4.actualS1_temporal_terminal_perturbation_has_true_velocity
#print axioms EMClassification.Tod4.actualS1_temporal_terminal_perturbation_controls_same_length

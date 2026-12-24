import TOD4_S1_ACTUAL_TEMPORAL_TERMINAL_TIMELIKE_PERTURBATION_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- On a genuinely open native phase room the true auxiliary length
of the terminal segment is stable under endpoint displacement. No
extension of the physical density across the old chart is assumed. -/
theorem actualS1_temporal_terminal_same_physical_length_from_local_density
    (γ v : ℝ→SpaceTimeModel) (gC : Continuous γ) (vC : Continuous v)
    (O : Set (SpaceTimeModel×SpaceTimeModel)) (Oo : IsOpen O) (P : ∀ t∈Icc (0:ℝ) 1,(γ t,v t)∈O)
    (ρ : (SpaceTimeModel×SpaceTimeModel)→ℝ) (ρC : ContinuousOn ρ O) (ε : ℝ) (ε0 : 0<ε) :
    ∃ U : Set SpaceTimeModel,IsOpen U ∧ 0∈U ∧
      ∀ z∈U,(∀ t∈Icc (0:ℝ) 1,actualS1TemporalTerminalPair γ v (t,z)∈O) ∧
        |(∫ t in (0:ℝ)..1,ρ (actualS1TemporalTerminalPair γ v (t,z)))-
          (∫ t in (0:ℝ)..1,ρ (γ t,v t))|<ε := by
  let f := actualS1TemporalTerminalPair γ v
  let h : ℝ×SpaceTimeModel→(SpaceTimeModel×SpaceTimeModel) := fun p=>(γ p.1,v p.1)
  have FC : Continuous f :=
    ((gC.comp continuous_fst).add (continuous_fst.smul continuous_snd)).prodMk
      ((vC.comp continuous_fst).add continuous_snd)
  have HC : Continuous h := (gC.comp continuous_fst).prodMk (vC.comp continuous_fst)
  let J := f ⁻¹' O∩h ⁻¹' O
  have Jo : IsOpen J := (Oo.preimage FC).inter (Oo.preimage HC)
  let r := fun p=>ρ (f p)-ρ (h p)
  let A := J∩{p : ℝ×SpaceTimeModel | |r p|<ε/2}
  have Ao : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro p R
    have rC : ContinuousAt r p :=
      (((ρC (f p) R.1.1).continuousAt (Oo.mem_nhds R.1.1)).comp FC.continuousAt).sub
        (((ρC (h p) R.1.2).continuousAt (Oo.mem_nhds R.1.2)).comp HC.continuousAt)
    exact inter_mem (Jo.mem_nhds R.1) (rC.abs.tendsto.eventually (Iio_mem_nhds R.2))
  have AZ : Icc (0:ℝ) 1 ×ˢ ({(0:SpaceTimeModel)} : Set SpaceTimeModel)⊆A := by
    rintro ⟨t,z⟩ ⟨T,Z⟩
    have Z0 : z=0 := mem_singleton_iff.mp Z
    subst z
    have E : f (t,0)=h (t,0) := by simp only [f,h,actualS1TemporalTerminalPair,smul_zero,add_zero]
    have hh : h (t,0)∈O := P t T
    refine ⟨⟨by change f (t,0)∈O; rwa [E],hh⟩,?_⟩
    change |ρ (f (t,0))-ρ (h (t,0))|<ε/2
    rw [E,sub_self,abs_zero]
    exact half_pos ε0
  obtain ⟨T,U,_,Uo,AT,AU,TU⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton Ao AZ
  refine ⟨U,Uo,AU (mem_singleton _),fun z Z=>?_⟩
  have Q (t : ℝ) (S : t∈Icc (0:ℝ) 1) : (t,z)∈A := TU (show (t,z)∈T×ˢU from ⟨AT S,Z⟩)
  refine ⟨fun t S=>(Q t S).1.1,?_⟩
  let a := fun t : ℝ=>ρ (f (t,z))
  let b := fun t : ℝ=>ρ (h (t,z))
  have aC : ContinuousOn a (Icc (0:ℝ) 1) := ρC.comp
    (FC.comp (continuous_id.prodMk continuous_const)).continuousOn (fun t T=>(Q t T).1.1)
  have bC : ContinuousOn b (Icc (0:ℝ) 1) := ρC.comp
    (HC.comp (continuous_id.prodMk continuous_const)).continuousOn (fun t T=>(Q t T).1.2)
  have B (t : ℝ) (S : t∈uIoc (0:ℝ) 1) : ‖a t-b t‖≤ε/2 := by
    have S' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc S
    simpa only [Real.norm_eq_abs] using (show |r (t,z)|<ε/2 from (Q t S').2).le
  change |(∫ t in (0:ℝ)..1,a t)-(∫ t in (0:ℝ)..1,b t)|<ε
  rw [←intervalIntegral.integral_sub (aC.intervalIntegrable_of_Icc zero_le_one) (bC.intervalIntegrable_of_Icc zero_le_one),
    ←Real.norm_eq_abs]
  have D : ‖∫ t in (0:ℝ)..1,a t-b t‖≤ε/2 := by
    simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const B
  exact D.trans_lt (half_lt_self ε0)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_terminal_same_physical_length_from_local_density

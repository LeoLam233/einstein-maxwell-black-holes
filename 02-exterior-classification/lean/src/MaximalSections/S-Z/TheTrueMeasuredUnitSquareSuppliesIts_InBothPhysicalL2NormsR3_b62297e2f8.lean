import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_PHYSICAL_SCREEN_COMPACTNESS_R2
import Mathlib.MeasureTheory.Measure.WithDensity

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

/-- On one actual closed coordinate square the same measured angular
Jacobian controls both L² norms. The change of measure and both
readers use the original scalar and the true coordinate inverse.
The coefficient bounds are obtained from the actual continuous
positive density, not introduced as another measure. -/
theorem c30rTod5_the_true_measured_unit_square_gives_both_quasipreserving_readers_and_both_native_L2_linear_maps
    {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (S:Set X) (Sₘ:MeasurableSet S)
    (q:X→ℝ×ℝ) (qₘ:Measurable q) (b:ℝ×ℝ→X) (bₘ:Measurable b)
    (back:∀x∈S,b (q x)=x)
    (W:Set (ℝ×ℝ)) (Wₘ:MeasurableSet W)
    (density:ℝ×ℝ→ℝ)
    (dc:ContinuousOn density (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1))
    (dp:∀z∈Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1,0<density z)
    (cover:actualNHScreenSquare 0 0⊆W)
    (read:(μ.restrict S).map q=(((volume:Measure ℝ).prod volume).withDensity
      (fun z=>ENNReal.ofReal (density z))).restrict W) :
    let V:=S∩q ⁻¹' actualNHScreenSquare 0 0
    let ν:=actualNHScreenSquareMeasure 0 0
    Measure.QuasiMeasurePreserving q (μ.restrict V) ν ∧
    Measure.QuasiMeasurePreserving b ν (μ.restrict V) ∧
    ∃ (toLocal : Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 ν) (toOrig : Lp ℝ 2 ν→L[ℝ]Lp ℝ 2 μ),
      (∀ u,(toLocal u:ℝ×ℝ→ℝ)=ᵐ[ν] (fun z=>u (b z))) ∧
      ∀ u,(toOrig u:X→ℝ)=ᵐ[μ] V.indicator (fun x=>u (q x)) := by
  classical
  intro V ν
  let J:=actualNHScreenSquare 0 0
  let K:=Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1
  let d : ℝ×ℝ→ℝ≥0∞:=fun z=>ENNReal.ofReal (density z)
  let L:Measure (ℝ×ℝ):=(volume:Measure ℝ).prod volume
  let η:Measure (ℝ×ℝ):=(μ.restrict V).map q
  have Jm : MeasurableSet J := actualNH_screen_square_measurable 0 0
  have Vm : MeasurableSet V := Sₘ.inter (qₘ Jm)
  have JK : J⊆K := by
    intro z Z
    exact ⟨⟨Z.1.1.le,by simpa using Z.1.2⟩,⟨Z.2.1.le,by simpa using Z.2.2⟩⟩
  have Kc : IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have Kn : K.Nonempty:=⟨(0,0),⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩⟩
  obtain ⟨p,pK,low⟩:=Kc.exists_isMinOn Kn dc
  obtain ⟨u,uK,high⟩:=Kc.exists_isMaxOn Kn dc
  let l:=ENNReal.ofReal (density p)
  let h:=ENNReal.ofReal (density u)
  have lp:l≠0:=(ENNReal.ofReal_pos.mpr (dp p pK)).ne'
  have lf:l≠⊤:=ENNReal.ofReal_ne_top
  have hf:h≠⊤:=ENNReal.ofReal_ne_top
  have eq : η=ν.withDensity d := by
    have mapCut : η=((μ.restrict S).map q).restrict J := by
      ext A Aₘ
      change ((μ.restrict V).map q) A=(((μ.restrict S).map q).restrict J) A
      rw [Measure.map_apply qₘ Aₘ,Measure.restrict_apply (qₘ Aₘ),
        Measure.restrict_apply Aₘ,Measure.map_apply qₘ (Aₘ.inter Jm),
        Measure.restrict_apply (qₘ (Aₘ.inter Jm))]
      congr 1
      ext x
      simp [V,J,and_left_comm,and_comm]
    rw [mapCut,read,Measure.restrict_restrict Jm,inter_eq_left.mpr cover,
      restrict_withDensity Jm]
    rfl
  have Lower : l • ν≤η := by
    rw [eq,←withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem Jm] with z Z
    exact ENNReal.ofReal_le_ofReal (low (JK Z))
  have Upper : η≤h • ν := by
    rw [eq,←withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem Jm] with z Z
    exact ENNReal.ofReal_le_ofReal (high (JK Z))
  have ni : ν≤l⁻¹ • η := by
    have e:=smul_le_smul_left l⁻¹ Lower
    rwa [smul_smul,ENNReal.inv_mul_cancel lp lf,one_smul] at e
  have bInv : η.map b=μ.restrict V := by
    change (((μ.restrict V).map q).map b)=_
    rw [Measure.map_map bₘ qₘ]
    have e : b∘q=ᵐ[μ.restrict V] id := by
      filter_upwards [ae_restrict_mem Vm] with x X
      exact back x X.1
    rw [Measure.map_congr e,Measure.map_id]
  have preserve : MeasurePreserving b η (μ.restrict V) := ⟨bₘ,bInv⟩
  let cut : Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 (μ.restrict V) :=
    Lp.LpToLpOfMeasureLeSMul (by exact ENNReal.one_ne_top)
      (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict V≤μ))
  let move : Lp ℝ 2 (μ.restrict V)→L[ℝ]Lp ℝ 2 η :=
    actualFillingL2ComposePreserving η (μ.restrict V) b preserve
  let flat : Lp ℝ 2 η→L[ℝ]Lp ℝ 2 ν :=
    Lp.LpToLpOfMeasureLeSMul (ENNReal.inv_ne_top.mpr lp) ni
  obtain ⟨out,outRead⟩:=actualNH_actual_screen_chart_has_bounded_L2_return μ ν V Vm q qₘ h hf Upper
  have ac : ν≪η := Measure.absolutelyContinuous_of_le_smul ni
  have qP : Measure.QuasiMeasurePreserving q (μ.restrict V) ν :=
    ⟨qₘ,Measure.absolutelyContinuous_of_le_smul Upper⟩
  have bP : Measure.QuasiMeasurePreserving b ν (μ.restrict V) :=
    preserve.quasiMeasurePreserving.mono_left ac
  refine ⟨qP,bP,flat.comp (move.comp cut),out,?_,outRead⟩
  intro u
  have cutRead : (cut u:X→ℝ)=ᵐ[μ.restrict V] (u:X→ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ u
  have moveRead : (move (cut u):ℝ×ℝ→ℝ)=ᵐ[η] fun z=>u (b z) :=
    (actualFilling_L2_compose_reads_exactly η (μ.restrict V) b preserve (cut u)).trans
      (preserve.quasiMeasurePreserving.ae_eq_comp cutRead)
  have flats : (flat (move (cut u)):ℝ×ℝ→ℝ)=ᵐ[ν] (move (cut u):ℝ×ℝ→ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ (move (cut u))
  exact flats.trans (ac.ae_eq moveRead)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_measured_unit_square_gives_both_quasipreserving_readers_and_both_native_L2_linear_maps
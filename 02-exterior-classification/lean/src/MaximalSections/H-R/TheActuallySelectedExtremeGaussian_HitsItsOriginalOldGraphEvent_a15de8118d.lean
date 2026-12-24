import C30RTod5TheSameActualOldExtremeAlphaRegraphRetainsItsOrbitAndBecomesUniformlySmallAtItsTrueRescaledRadiusR2
import C30RTod5TheSameActualExtremeClockReadsTheWholeSignedSwitchSpacetimeThroughItsLiteralOriginalScaledCorotatingWriterR2

namespace EMClassification.Tod4
open Set Filter Function C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The true corotating output at the old extreme graph has its own
small fixed-alpha height. The large stationary phase cancels by the
actual flow law, so the written angle is exactly the genuine slow
drift of the fixed alpha. Neither the old section nor the Gaussian
writer is solved for again. -/
theorem c30rTod5_the_same_actual_extreme_fixed_alpha_height_and_original_clock_write_the_very_same_physical_maximal_section_at_all_small_scales
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (b l s₀ B σ η Gmax:ℝ)(ss:σ^2=1)(ηp:0<η)(gm:0<Gmax)
    (γ:∀y,0<Γ y ∧ Γ y≤Gmax)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (u:Q→ℝ)(h:ℝ×C→ℝ)(tar:e.target=Ioi b×ˢ(univ:Set C))
    (height:∀q∈e.source,s₀≤(e q).1→|u q|≤B+17*(Real.exp (-(e q).1))^(-(1/2:ℝ)))
    (read:∀d>l,∀α:C,h (d,α)=σ*u (e.symm (d,P.eval (-h (d,α)) (Φ (α,-(Real.exp (-d)*h (d,α))))))) :
    ∀δ>0,∃ε₀>0,∀ε∈Ioo (0:ℝ) ε₀,∀x∈Icc (1/4:ℝ) 4,∀α:C,
      let d:= -Real.log (ε*x)
      let v:=ε*h (d,α)
      let β:=Φ (α,-(x*v))
      let y:=P.eval (-(v/ε)) β
      let q:=e.symm (d,y)
      l<d ∧ q∈e.source ∧ e q=(d,y) ∧ |v|≤δ/2 ∧
        ∀i:C,β∈(chartAt Ω i).source→
          let z:=c30rTod5CanonicalTravelSlots.symm (v,x,(chartAt Ω i) β)
          originalChargedScaledCorotatingEvent J i Γ Φ ε z=(N.product (u q,q)).val:=by
  intro δ δp
  obtain ⟨d₀,d₀p,grow⟩:=
    c30rTod5_the_actual_fixed_alpha_regraph_of_the_same_old_extreme_section_keeps_its_true_label_clock_and_uniformly_small_scaled_height
      e P.eval Φ b l s₀ B σ ss u h tar height read δ δp
  let ε₀:=min d₀ (η/(4*Gmax))
  refine ⟨ε₀,lt_min d₀p (div_pos ηp (mul_pos (by norm_num) gm)),?_⟩
  intro ε ep x R α d v β y q
  have window:ε∈Ioo (0:ℝ) d₀:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
  obtain ⟨late,source,orbit,time,hsmall⟩:=grow ε window x R α
  refine ⟨late,source,orbit,hsmall,?_⟩
  intro i ib z
  have rp:0<ε*x:=mul_pos ep.1 ((by norm_num:0<(1/4:ℝ)).trans_le R.1)
  have time₀:σ*ε*u q=v:=by
    rw [show σ*ε*u q=σ*(ε*u q) by ring,time]
    linear_combination v*ss
  have time₁:σ*u q=v/ε:=(eq_div_iff ep.1.ne').2 (by linear_combination time₀)
  have moved:P.eval (σ*u q) y=β:=by
    rw [time₁,show y=P.eval (-(v/ε)) β from rfl,←P.add,add_neg_cancel,P.zero]
  have yb:P.eval (σ*u q) y∈(chartAt Ω i).source:=moved.symm ▸ ib
  have er:ε<η/(4*Gmax):=ep.2.trans_le (min_le_right _ _)
  have em:ε*(4*Gmax)<η:=(lt_div_iff₀ (mul_pos (by norm_num) gm)).mp er
  have gp:Γ y*(ε*x)∈Ioo (0:ℝ) η:=by
    refine ⟨mul_pos (γ y).1 rp,?_⟩
    have H₁:Γ y*(ε*x)≤Gmax*(ε*4):=
      mul_le_mul (γ y).2 (mul_le_mul_of_nonneg_left R.2 ep.1.le) rp.le gm.le
    exact H₁.trans_lt (by nlinarith only [em])
  have out:=c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time
    N e J Γ Φ P σ l η invP invΦ comm flight event i ε x rp (u q) y yb late gp
  change (N.product (u q,q)).val=
    originalChargedScaledCorotatingEvent J i Γ Φ ε
      (c30rTod5CanonicalTravelSlots.symm (σ*ε*u q,x,(chartAt Ω i) (P.eval (σ*u q) y))) at out
  rw [time₀,moved] at out
  exact out.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_extreme_fixed_alpha_height_and_original_clock_write_the_very_same_physical_maximal_section_at_all_small_scales

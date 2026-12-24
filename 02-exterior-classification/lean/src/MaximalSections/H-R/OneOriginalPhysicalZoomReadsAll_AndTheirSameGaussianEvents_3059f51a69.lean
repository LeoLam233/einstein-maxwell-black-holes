import C30RTod5TheSameTrueFixedAlphaExtremeHeightIsSmoothInItsOriginalNativeWindowAndRegistersTheActualUncutGraphEventThroughoutThatWindowR4

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)
local notation "I₃" => (RModel.prod I₂)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace A C][IsManifold I₂ ∞ C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The physical zoom and its smallness threshold are selected before the height
or retained depth window. Every late compact height satisfying its true end
estimate is read on the same genuine uncut fixed-alpha roof, without extending
it across the clipped join. -/
theorem c30rTod5_the_actual_retained_extreme_depth_windows_all_pay_their_own_fixed_alpha_height_and_original_scaled_graph_events_with_one_earlier_physical_scale
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (b l B σ η Gmax:ℝ)(ss:σ^2=1)(ηp:0<η)(gm:0<Gmax)
    (γ:∀y,0<Γ y ∧ Γ y≤Gmax)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (tar:e.target=Ioi b×ˢ(univ:Set C))
    (i:C)(as:ContMDiffOn I₂ I₂ ∞ (chartAt A i).symm (chartAt A i).target):
    ∀d>0,∃ε₀>0,∀ε∈Ioo (0:ℝ) ε₀,∀(D:Set ℝ)
      (_:∀x∈Icc (1/4:ℝ) 4,-Real.log (ε*x)∈D)
      (u:Q→ℝ)(h:ℝ×C→ℝ)
      (_:∀s∈D,∀y:C,|u (e.symm (s,y))|≤B+17*(Real.exp (-s))^(-(1/2:ℝ)))
      (_:∀s∈D,∀α:C,h (s,α)=σ*u (e.symm (s,P.eval (-h (s,α)) (Φ (α,-(Real.exp (-s)*h (s,α)))))))
      (_:ContMDiffOn I₃ RModel ∞ h (D×ˢ(univ:Set C))),
      let a:=chartAt A i
      let ζ:V→A:=fun x=>(x 1,x 2)
      let depth:V→ℝ:=fun x=> -Real.log (ε*x 0)
      let U:={x:V|x 0∈Ioo (1/4:ℝ) 4 ∧ ζ x∈a.target}
      let v:V→ℝ:=fun x=>ε*h (depth x,a.symm (ζ x))
      let j:=actualGraphTiltedRepackImmersion v
      let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
      let X:=originalChargedScaledCorotatingEvent J i Γ Φ ε
      let β:=fun x:V=>Φ (a.symm (ζ x),-(x 0*v x))
      let q:=fun x:V=>e.symm (depth x,P.eval (-(v x/ε)) (β x))
      IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧
      ∀x∈U,|v x|≤d/2 ∧ q x∈e.source ∧
        (β x∈a.source→X (Ψ (j x))=(N.product (u (q x),q x)).val):=by
  intro d dp
  obtain ⟨η₀,η₀p,small⟩:=
    c30rTod5_the_actual_extreme_square_root_height_bound_is_small_on_the_whole_true_buffered_scaled_ratio_window B d dp
  let ε₀:=min η₀ (min (Real.exp (-max b l)/4) (η/(4*Gmax)))
  have ep₀:0<ε₀:=lt_min η₀p (lt_min (by positivity) (div_pos ηp (mul_pos (by norm_num) gm)))
  refine ⟨ε₀,ep₀,?_⟩
  intro ε ep D buffer u h height read hs a ζ depth U v j Ψ X β q
  have eη:ε<η₀:=ep.2.trans_le (min_le_left _ _)
  have ed:ε<Real.exp (-max b l)/4:=ep.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have eg:ε<η/(4*Gmax):=ep.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have roof(x:ℝ)(R:x∈Icc (1/4:ℝ) 4)(α:C):
      let dep:=-Real.log (ε*x)
      let t:=ε*h (dep,α)
      let β':=Φ (α,-(x*t))
      let y:=P.eval (-(t/ε)) β'
      let q':=e.symm (dep,y)
      q'∈e.source ∧ |t|≤d/2 ∧
      ∀i:C,β'∈(chartAt A i).source→
        originalChargedScaledCorotatingEvent J i Γ Φ ε
          (c30rTod5CanonicalTravelSlots.symm (t,x,(chartAt A i) β'))=(N.product (u q',q')).val:=by
    intro dep t β' y q'
    have pos:0<ε*x:=mul_pos ep.1 ((by norm_num:0<(1/4:ℝ)).trans_le R.1)
    have rsm:ε*x<Real.exp (-max b l):=by
      have x4:=mul_le_mul_of_nonneg_left R.2 ep.1.le
      linarith only [ed,x4]
    have deep:max b l<dep:=by
      have h:=Real.log_lt_log pos rsm
      rw [Real.log_exp] at h
      change max b l< -Real.log (ε*x)
      linarith only [h]
    have tgt:(dep,y)∈e.target:=by
      rw [tar]
      exact ⟨(le_max_left _ _).trans_lt deep,mem_univ y⟩
    have εx:Real.exp (-dep)=ε*x:=by
      change Real.exp (-(-Real.log (ε*x)))=ε*x
      rw [neg_neg,Real.exp_log pos]
    have clock:t/ε=h (dep,α):=by
      change (ε*h (dep,α))/ε=h (dep,α)
      field_simp [ep.1.ne']
    have angle:x*t=Real.exp (-dep)*h (dep,α):=by rw [εx];dsimp only [t];ring
    have hD:dep∈D:=buffer x R
    have exactHeight:h (dep,α)=σ*u q':=by
      change h (dep,α)=σ*u (e.symm (dep,P.eval (-(t/ε)) (Φ (α,-(x*t)))))
      simpa only [clock,angle] using read dep hD α
    have sA:|σ|=1:=(sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,ss,one_pow])
    have hnum:=height dep hD y
    change |u q'|≤_ at hnum
    rw [εx] at hnum
    have tmo:σ*ε*u q'=t:=by
      change _=ε*h (dep,α)
      rw [exactHeight]
      ring
    refine ⟨e.map_target tgt,?_,?_⟩
    · rw [←tmo,show σ*ε*u q'=σ*(ε*u q') by ring,abs_mul,sA,one_mul]
      exact small ε ⟨ep.1,eη⟩ x R _ hnum
    · intro i ib
      have t₁:σ*u q'=t/ε:=(eq_div_iff ep.1.ne').2 (by linear_combination tmo)
      have moved:P.eval (σ*u q') y=β':=by
        rw [t₁,show y=P.eval (-(t/ε)) β' from rfl,←P.add,add_neg_cancel,P.zero]
      have yb:P.eval (σ*u q') y∈(chartAt A i).source:=moved.symm ▸ ib
      have em:ε*(4*Gmax)<η:=(lt_div_iff₀ (mul_pos (by norm_num) gm)).mp eg
      have gp:Γ y*(ε*x)∈Ioo (0:ℝ) η:=by
        refine ⟨mul_pos (γ y).1 pos,?_⟩
        have H₁:Γ y*(ε*x)≤Gmax*(ε*4):=
          mul_le_mul (γ y).2 (mul_le_mul_of_nonneg_left R.2 ep.1.le) pos.le gm.le
        exact H₁.trans_lt (by nlinarith only [em])
      have out:=c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time
        N e J Γ Φ P σ l η invP invΦ comm flight event i ε x pos (u q') y yb ((le_max_right _ _).trans_lt deep) gp
      change (N.product (u q',q')).val=originalChargedScaledCorotatingEvent J i Γ Φ ε
        (c30rTod5CanonicalTravelSlots.symm (σ*ε*u q',x,(chartAt A i) (P.eval (σ*u q') y))) at out
      rw [tmo,moved] at out
      exact out.symm
  let r₀:V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) 0
  let r₁:V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) 1
  let r₂:V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) 2
  have zc:ContDiff ℝ ∞ ζ:=by
    change ContDiff ℝ ∞ (fun x:V=>(r₁ x,r₂ x))
    exact r₁.contDiff.prodMk r₂.contDiff
  have rc:ContDiff ℝ ∞ (fun x:V=>x 0):=r₀.contDiff
  have Uo:IsOpen U:=(isOpen_Ioo.preimage rc.continuous).inter (a.open_target.preimage zc.continuous)
  have rp(x:V)(hx:x∈U):0<ε*x 0:=mul_pos ep.1 ((by norm_num:0<(1/4:ℝ)).trans hx.1.1)
  have dc:ContDiffOn ℝ ∞ depth U:=
    ((contDiffOn_const.mul rc.contDiffOn).log (fun x hx=>(rp x hx).ne')).neg
  have dm:ContMDiffOn CutModel RModel ∞ depth U:=contMDiffOn_iff_contDiffOn.mpr dc
  have zm:ContMDiffOn CutModel I₂ ∞ ζ U:=contMDiffOn_iff_contDiffOn.mpr zc.contDiffOn
  have am:ContMDiffOn CutModel I₂ ∞ (a.symm∘ζ) U:=
    as.comp zm (fun _ hx=>hx.2)
  have maps:MapsTo (fun x=>(depth x,a.symm (ζ x))) U (D×ˢ(univ:Set C)):=by
    intro x hx
    exact ⟨buffer (x 0) (Ioo_subset_Icc_self hx.1),mem_univ _⟩
  have hm:ContMDiffOn CutModel RModel ∞ (fun x=>h (depth x,a.symm (ζ x))) U:=
    hs.comp (dm.prodMk am) maps
  refine ⟨Uo,contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp hm),?_⟩
  intro x hx
  obtain ⟨qS,hv,hit⟩:=roof (x 0) (Ioo_subset_Icc_self hx.1) (a.symm (ζ x))
  refine ⟨hv,qS,fun b=>?_⟩
  have eq:Ψ (j x)=c30rTod5CanonicalTravelSlots.symm (v x,x 0,a (β x)):=by
    change c30rTod5CanonicalTravelSlots.symm
      (v x,x 0,a (Φ (a.symm (ζ x),(-1)*(x 0*v x))))=_
    rw [neg_one_mul]
  rw [eq]
  exact hit i b

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_retained_extreme_depth_windows_all_pay_their_own_fixed_alpha_height_and_original_scaled_graph_events_with_one_earlier_physical_scale

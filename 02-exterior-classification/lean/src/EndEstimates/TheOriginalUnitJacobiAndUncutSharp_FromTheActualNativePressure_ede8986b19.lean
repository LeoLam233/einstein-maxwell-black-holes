import C30RTod5TheAlreadyCountedZeroGravityEndSuppliesOneActualFixedAlphaMeasurementBaseBeforeAnyLateNativeRoot
import C30RTod5OneActualRetainedExtremeCompactSolutionBuildsItsSameWholeFixedAlphaHeightFromItsTrueMaterialClockAndPowerBoundR3
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
variable {M S C:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

theorem c30rTod6_the_same_original_native_maximal_graph_has_nonnegative_spatial_tangent_image_for_its_own_true_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (s₁:ℝ)(sunit:s₁∈Icc (0:ℝ) 1)(u:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let S:=fun q:Q=>(N.product (u q,q)).val
    ContMDiff CutModel RModel ∞ u→
    (∀q,c30rTod5CofinalNativeMaximalAt N Qe s₁ q (c30rNativeHeight H u q))→
    ∀q:Q,∀v:TangentSpace CutModel q,0≤c30rGlobalSharpTensor Qe s₁ (S q)
      (mfderiv CutModel STModel S q v) (mfderiv CutModel STModel S q v):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro S us law q v
  let e:=extChartAt CutModel q
  let b:=c30rModelCenter H q
  let w:=c30rNativeHeight H u q
  let z:=c30rHeightPoint w b
  let U:=c30rLocalGraphInSpacetime N q w
  have eq₀:q∈e.source:=mem_extChartAt_source q
  have eb:b∈e.target:=e.map_source eq₀
  have zi:c30rInsideSource H q z:=by
    change (actualAxisRepack (c30rHeightPoint w b)).2∈e.target
    rw [c30rHeightPoint_spatial]
    exact eb
  have ini:ContMDiffAt CutModel CutModel ∞ e.symm b:=
    (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds eb)
  have fin:ContMDiffAt CutModel CutModel ∞ e q:=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using eq₀)
  have wS:ContDiffAt ℝ ∞ w b:=contMDiffAt_iff_contDiffAt.mp (us.contMDiffAt.comp b ini)
  have wd:=wS.differentiableAt (by simp)
  have jp:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b
    (wd.hasFDerivAt.prodMk (hasFDerivAt_id b))
  have fD:MDifferentiableAt CutModel STModel U b:=
    ((c30rSourceRoomSmooth N q z zi).mdifferentiableAt (by simp)).comp b jp.differentiableAt.mdifferentiableAt
  have same:U∘e=ᶠ[𝓝 q]S:=by
    filter_upwards [(isOpen_extChartAt_source (I:=CutModel) q).eventually_mem eq₀] with p hp
    change (N.product ((actualAxisRepack (actualAxisRepack.symm (u (e.symm (e p)),e p))).1,
      e.symm (actualAxisRepack (actualAxisRepack.symm (u (e.symm (e p)),e p))).2)).val=_
    simp only [ContinuousLinearEquiv.apply_symm_apply,e.left_inv hp,S]
  have event:U b=S q:=c30rSourceRoom_reads_graph_event N q u
  let a:=mfderiv CutModel CutModel e q v
  have cp:mfderiv CutModel STModel S q v=mfderiv CutModel STModel U b a:=
    (congrArg (fun f:V→L[ℝ]E=>f v) same.mfderiv_eq).symm.trans
      (mfderiv_comp_apply (I:=CutModel) (I':=CutModel) (I'':=STModel) q fD (fin.mdifferentiableAt (by simp)) v)
  rw [cp,←event]
  by_cases az:a=0
  · simp only [az,map_zero,ContinuousLinearMap.zero_apply,le_refl]
  · exact (c30rActualSharpGraphIsSpacelikeOnAllOriginalTangents N Qe q s₁ sunit w b wd zi
      (by rw [show c30rLocalGraphInSpacetime N q w b=S q from event];exact gap _ (N.product (u q,q)).property) (law q).2 a az).1.le

/-- The already solved unit or deformed maximal section is recut once, on its full true
end.  The fixed angular coordinate is shared by every later scale and every
exponent.  Both positive and negative values of the time coordinate are
included in the same recut. -/
theorem c30rTod6_the_original_already_solved_unit_or_horizontal_graph_has_one_actual_extreme_fixed_alpha_regraph_with_its_own_true_subcritical_values_and_physical_events
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(time:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (e:OpenPartialHomeomorph Q (ℝ×C))(P:StationaryFlow C)(l a:ℝ)
    (B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e P l)
    (target:e.target=Ioi a×ˢ(univ:Set C))
    (s₁:ℝ)(sunit:s₁∈Icc (0:ℝ) 1)(u:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→ContMDiff CutModel RModel ∞ u→
    (∀q,c30rTod5CofinalNativeMaximalAt N Qe s₁ q (c30rNativeHeight H u q))→
    (∀β:ℝ,0<β→β<1→∃b A:ℝ,0≤A ∧ ∀q∈e.source,b≤(e q).1→
      |u q|≤A+(1+32*β)*(Real.exp (-(e q).1))^(-β))→
    let σ:=orientedStationaryTime B.up 1
    let r:=fun d:ℝ=>Real.exp (-d)
    let f:=fun z:ℝ×C=>σ*u (e.symm z)
    ∃b>max a l,∃h:ℝ×C→ℝ,
      ContMDiffOn I₃ RModel ∞ h (Ioi b×ˢ(univ:Set C)) ∧
      EqOn (h∘(fun z:ℝ×C=>(z.1,B.Φ (P.eval (f z) z.2,r z.1*f z)))) f (Ioi b×ˢ(univ:Set C)) ∧
      (∀d>b,∀α:C,h (d,α)=σ*u (e.symm (d,P.eval (-h (d,α)) (B.Φ (α,-(r d*h (d,α))))))) ∧
      ∀β:ℝ,0<β→β<1→∃ε₀>0,∃K≥0,∀ε∈Ioo (0:ℝ) ε₀,∀y∈Icc (1/4:ℝ) 4,∀α:C,
        let s:= -Real.log (ε*y)
        let z:=ε*h (s,α)
        let θ:=B.Φ (α,-(y*z))
        let q:=e.symm (s,P.eval (-(z/ε)) θ)
        b<s ∧ e q=(s,P.eval (-(z/ε)) θ) ∧ |z|≤K*ε^(1-β) ∧
          ∀i:C,θ∈(chartAt Ω i).source → originalChargedScaledCorotatingEvent B.J i B.Γ B.Φ ε
            (c30rTod5CanonicalTravelSlots.symm (z,y,(chartAt Ω i) θ))=(N.product (u q,q)).val:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro es us law heights σ r f
  obtain ⟨h₀,A₀,Ap,half⟩:=heights (1/2) (by norm_num) (by norm_num)
  let b:=max (max a l) (max (max h₀ 0) (-Real.log B.d))+1
  have b₁:max a l < b:=lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have b₂:max (max h₀ 0) (-Real.log B.d)<b:=lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have ab:a<b:=(le_max_left _ _).trans_lt b₁
  have lb:l≤b:=((le_max_right _ _).trans_lt b₁).le
  have dh:h₀≤b:=((le_max_left _ _).trans (le_max_left _ _)).trans b₂.le
  have Bpos:0≤b:=((le_max_right _ _).trans (le_max_left _ _)).trans b₂.le
  have bd:Real.exp (-b)≤B.d:=by
    rw [←Real.exp_log B.dp]
    exact Real.exp_le_exp.mpr (by linarith only [(le_max_right (max h₀ 0) (-Real.log B.d)).trans b₂.le])
  have rhalf(d:ℝ)(dd:b<d)(y:C):|u (e.symm (d,y))|≤A₀+17*(r d)^(-(1/2:ℝ)):=by
    have yt:(d,y)∈e.target:=by rw [target];exact ⟨ab.trans dd,mem_univ _⟩
    have val:=half _ (e.map_target yt) (show h₀≤(e (e.symm (d,y))).1 by rw [e.right_inv yt];exact dh.trans dd.le)
    rw [e.right_inv yt] at val
    norm_num at val ⊢ <;> exact val
  have field:=B.travel s₁ sunit
  have sig(t:ℝ):orientedStationaryTime B.up t=σ*t:=by cases h:B.up <;> simp [σ,h,orientedStationaryTime]
  have zero:∀d>b,∀y:C,
      let p:=B.J (B.Γ y*r d) (-Real.exp d,B.Φ (y,d))
      ∃h:p∈H.outside,e.symm (d,y)=H.actualOrbitProjection ⟨p,h⟩ ∧ T p=0:=by
    intro d dd y p
    let x:=N.product (0,e.symm (d,y))
    have xp:x.val=p:=B.event d (lb.trans_lt dd) y
    refine ⟨xp ▸ x.property,?_⟩
    have rx:(⟨p,xp ▸ x.property⟩:H.actualOutsideOpen)=x:=Subtype.ext xp.symm
    have e₀:=time (⟨p,xp ▸ x.property⟩:H.actualOutsideOpen)
    rw [rx] at e₀
    have eq:(0,e.symm (d,y))=(T x.val,H.actualOrbitProjection x):=(N.product.symm_apply_apply _).symm.trans e₀
    refine ⟨?_,?_⟩
    · rw [rx]
      exact congrArg Prod.snd eq
    · rw [←xp]
      exact (congrArg Prod.fst eq).symm
  let G:=fun (ρ t:ℝ)(y:C)=>let a:=B.Φ (y,-Real.log ρ); B.J (B.Γ a*ρ) (t-1/ρ,a)
  have flowG:∀ρ∈Ioo (0:ℝ) B.d,∀t v θ,G ρ (t+orientedStationaryTime B.up v) (P.eval (orientedStationaryTime B.up v) θ)=
      H.flow.eval v (G ρ t θ):=by
    intro ρ rr t v θ
    let a:=B.Φ (θ,-Real.log ρ)
    have gg:B.Γ a*ρ∈Ioo (0:ℝ) B.η:=by
      exact ⟨mul_pos (B.boundΓ a).1 rr.1,((mul_le_mul_of_nonneg_right (B.boundΓ a).2 rr.1.le).trans_lt
        (mul_lt_mul_of_pos_left rr.2 B.Rp)).trans_le (by simpa only [mul_comm] using B.accepted)⟩
    have move:B.Φ (P.eval (orientedStationaryTime B.up v) θ,-Real.log ρ)=P.eval (σ*v) a:=by
      rw [sig,B.commute]
    change B.J (B.Γ (B.Φ (P.eval (orientedStationaryTime B.up v) θ,-Real.log ρ))*ρ)
      (t+orientedStationaryTime B.up v-1/ρ,B.Φ (P.eval (orientedStationaryTime B.up v) θ,-Real.log ρ))=
      H.flow.eval v (B.J (B.Γ a*ρ) (t-1/ρ,a))
    rw [move,B.invP,sig,B.flight (B.Γ a*ρ) gg (t-1/ρ,a) v]
    have k:t+σ*v-1/ρ=t-1/ρ+σ*v:=by ring
    rw [k]

  have size(z:ℝ×C)(hz:z∈Ioi b×ˢ(univ:Set C)):|r z.1*u (e.symm z)|≤A₀+17:=by
    have rp:0<r z.1:=Real.exp_pos _
    have ra:r z.1≤1:=by
      simpa only [r,Real.exp_zero] using (Real.exp_le_exp.mpr (show -z.1≤0 from neg_nonpos.mpr (Bpos.trans hz.1.le)))
    have rpow:r z.1*(r z.1)^(-(1/2:ℝ))=(r z.1)^(1/2:ℝ):=by
      calc
        _=(r z.1)^(1:ℝ)*(r z.1)^(-(1/2:ℝ)):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add rp];norm_num
    have root:(r z.1)^(1/2:ℝ)≤1:=by rw [←Real.sqrt_eq_rpow];exact (Real.sqrt_le_sqrt ra).trans_eq Real.sqrt_one
    rw [abs_mul,abs_of_pos rp]
    calc
      _≤r z.1*(A₀+17*(r z.1)^(-(1/2:ℝ))):=mul_le_mul_of_nonneg_left (rhalf z.1 hz.1 z.2) rp.le
      _=A₀*r z.1+17*(r z.1)^(1/2:ℝ):=by rw [mul_add,mul_left_comm (r z.1) 17,rpow,mul_comm (r z.1) A₀]
      _≤A₀+17:=by nlinarith only [mul_le_mul_of_nonneg_left ra Ap,root]
  obtain ⟨h,hs,_,same,back⟩:=
    c30rTod5_the_actual_late_compact_sharp_section_has_its_own_unchanged_fixed_alpha_recut_on_each_retained_open_depth_window
      N (c30rGlobalSharpTensor Qe s₁) T time e b B.d bd B.up P.eval B.J B.Γ B.Φ B.W B.rS B.φS P.zero P.add B.φ₀ B.φa B.drift B.invΦ
      zero (Ioi b) isOpen_Ioi Subset.rfl (by rw [target];exact Set.prod_mono (Ioi_subset_Ioi ab.le) Subset.rfl)
      univ isOpen_univ (subset_univ _) field u (A₀+17) (by linarith only [Ap])
      flowG es us.contMDiffOn size (fun z _ v=>c30rTod6_the_same_original_native_maximal_graph_has_nonnegative_spatial_tangent_image_for_its_own_true_parameter N Qe s₁ sunit u gap us law (e.symm z) v)
  have read(d:ℝ)(dd:b<d)(α:C):h (d,α)=σ*u (e.symm (d,P.eval (-h (d,α)) (B.Φ (α,-(r d*h (d,α)))))):=by
    exact (back (show (d,α)∈Ioi b×ˢ(univ:Set C) from ⟨dd,mem_univ α⟩)).symm
  have signs:σ^2=1:=by cases h:B.up <;> norm_num [σ,h,orientedStationaryTime]
  have signAbs:|σ|=1:=by cases h:B.up <;> norm_num [σ,h,orientedStationaryTime]
  have height₀:∀q∈e.source,b≤(e q).1→|u q|≤A₀+17*(Real.exp (-(e q).1))^(-(1/2:ℝ)):=by
    intro q hq dep
    have hh:=half q hq (dh.trans dep)
    norm_num at hh ⊢
    exact hh
  obtain ⟨ε₁,ε₁p,evt⟩:=c30rTod5_the_same_actual_extreme_fixed_alpha_height_and_original_clock_write_the_very_same_physical_maximal_section_at_all_small_scales
      N e B.J B.Γ B.Φ P a b b A₀ σ B.η B.R signs B.ηp B.Rp B.boundΓ B.invP B.invΦ B.commute
      B.flight (fun t ht=>B.event t (lb.trans_lt ht)) u h target height₀ read 1 zero_lt_one
  refine ⟨b,b₁,h,hs,same,read,?_⟩
  intro β βp β₁
  obtain ⟨c,A,An,est⟩:=heights β βp β₁
  let ε₀:=min ε₁ (min 1 (Real.exp (-c)/4))
  have ε₀p:0<ε₀:=lt_min ε₁p (lt_min zero_lt_one (div_pos (Real.exp_pos _) (by norm_num)))
  let C₀:=(1+32*β)*(1/4:ℝ)^(-β)
  have cpos:0≤1+32*β:=by linarith only [βp]
  have c₀p:0≤C₀:=mul_nonneg cpos (Real.rpow_nonneg (by norm_num) _)
  refine ⟨ε₀,ε₀p,A+C₀,add_nonneg An c₀p,?_⟩
  intro ε er y yy α d v θ q
  have ee:ε≤1:=er.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4:ε*4<Real.exp (-c):=(lt_div_iff₀ (by norm_num:0<(4:ℝ))).mp (er.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨bd',qs,qv,_,hit⟩:=evt ε ⟨er.1,er.2.trans_le (min_le_left _ _)⟩ y yy α
  have yr:0<y:=(by norm_num:0<(1/4:ℝ)).trans_le yy.1
  have rp:0<ε*y:=mul_pos er.1 yr
  have cd:c≤d:=by
    have re:ε*y<Real.exp (-c):=(mul_le_mul_of_nonneg_left yy.2 er.1.le).trans_lt e4
    have hlog:=Real.log_lt_log rp re
    rw [Real.log_exp] at hlog
    dsimp only [d]
    linarith
  have use:=est q qs (by change c≤(e q).1;rw [show e q=(d,P.eval (-(v/ε)) θ) from qv];exact cd)
  have rq:r d=ε*y:=by simp [r,d,Real.exp_log rp]
  have ht:h (d,α)=σ*u q:=by
    have ve:v/ε=h (d,α):=by change (ε*h (d,α))/ε=_;field_simp [er.1.ne']
    change h (d,α)=σ*u (e.symm (d,P.eval (-(v/ε)) (B.Φ (α,-(y*v)))))
    rw [ve]
    have ident:y*v=r d*h (d,α):=by rw [rq];dsimp [v];ring
    rw [ident];exact read d bd' α
  rw [show e q=(d,P.eval (-(v/ε)) θ) from qv] at use
  change |u q|≤A+(1+32*β)*(r d)^(-β) at use
  rw [rq,Real.mul_rpow er.1.le yr.le] at use
  have yP:y^(-β)≤(1/4:ℝ)^(-β):=Real.rpow_le_rpow_of_nonpos (by norm_num) yy.1 (neg_nonpos.mpr βp.le)
  have eOne:ε≤ε^(1-β):=by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge er.1 ee (show 1-β≤1 by linarith))
  have ePow:ε*ε^(-β)=ε^(1-β):=by nth_rw 1 [←Real.rpow_one ε];rw [←Real.rpow_add er.1];congr 1 <;> ring
  refine ⟨bd',qv,?_,hit⟩
  change |ε*h (d,α)|≤(A+C₀)*ε^(1-β)
  rw [abs_mul,abs_of_pos er.1,ht,abs_mul,signAbs,one_mul]
  calc
    _≤ε*(A+(1+32*β)*(ε^(-β)*y^(-β))):=mul_le_mul_of_nonneg_left use er.1.le
    _=A*ε+((1+32*β)*y^(-β))*(ε*ε^(-β)):=by ring
    _≤A*ε^(1-β)+C₀*ε^(1-β):=by rw [ePow];exact add_le_add (mul_le_mul_of_nonneg_left eOne An) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left yP cpos) (Real.rpow_nonneg er.1.le _))
    _=(A+C₀)*ε^(1-β):=by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_original_native_maximal_graph_has_nonnegative_spatial_tangent_image_for_its_own_true_parameter
#print axioms EMClassification.Tod4.c30rTod6_the_original_already_solved_unit_or_horizontal_graph_has_one_actual_extreme_fixed_alpha_regraph_with_its_own_true_subcritical_values_and_physical_events

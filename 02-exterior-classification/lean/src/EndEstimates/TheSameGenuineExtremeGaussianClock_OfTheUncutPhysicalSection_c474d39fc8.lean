import C30RTod6TheActualUncutExtremeRoofPaysBothBufferedPhysicalHeightJetsInEveryLogarithmicChartOfItsSameMarkedDiracCylinderR2
import C30RTod6TheZeroTimeExtremeMarkAndItsActualUncutFixedAlphaRoofGiveTwoSmoothLogarithmicEndChartsOnTheSamePhysicalOrbits
import C30RTod6EveryActualZeroGravityMemberOfTheSameUncutGlobalSectionHasItsTrueFixedAlphaHeightJetAtAllSubcriticalOrders

namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Tod4 RestHarmonic C30RSeatEnds WedgeEdge ClassificationInput Recovery
open StationaryRicci StationaryTransform StationaryPrimitive ChartCovariance SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "W" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "CI" => RModel.prod I₂
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [TopologicalSpace S][ChartedSpace W S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod6NativeActualLogarithmicCylinderSameOriginalOrbitChart
 {K:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase K):=K.actualOrbitChartedSpace

/-- With this very Gaussian, fixed-alpha roof and physical clock, the two
logarithmic charts have the required zero mark and orbit flight, and the
actual recentered jets of the uncut section supply its whole analytic
cylinder input.  Neither a second chart existence claim nor a separate
finite or global Hessian estimate is an input. -/
theorem c30rTod6_the_same_original_extreme_Gaussian_zero_mark_and_actual_global_roof_pay_both_its_physical_logarithmic_charts_and_all_buffered_Dirac_height_rows
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(a l₀:ℝ)
 (head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e rot l₀)
 (target:e.target=Ioi a×ˢ(univ:Set C))
 (ef:ContMDiffOn CutModel CI ∞ e e.source)(ei:ContMDiffOn CI CutModel ∞ e.symm e.target)
 (time:M→ℝ)(clock:∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
 (w:Q→ℝ)(sw:ContMDiff CutModel RModel ∞ w)(σ:Q→H.actualOutsideOpen)
 (sectionRead:∀q,σ q=N.product (w q,q)) :
 let sign:=orientedStationaryTime head.up 1
 let rad:=fun x:ℝ=>Real.exp (-x)
 let f:=fun z:ℝ×C=>sign*w (e.symm z)
 ∀b₀>max a l₀,∀h:ℝ×C→ℝ,
 ContMDiffOn CI RModel ∞ h (Ioi b₀×ˢ(univ:Set C))→
 EqOn (h∘(fun z:ℝ×C=>(z.1,head.Φ (rot.eval (f z) z.2,rad z.1*f z)))) f (Ioi b₀×ˢ(univ:Set C))→
 (∀d>b₀,∀ζ:C,h (d,ζ)=sign*w (e.symm (d,rot.eval (-h (d,ζ)) (head.Φ (ζ,-(rad d*h (d,ζ)))))))→
 (∀i:C,let A:=chartAt Ω i
    let p:=c30rTod5ExtremeRatioOneSpatialFoot (A i)
    let U:=fun ε (x:W)=>ε*h (-Real.log (ε*x 0),A.symm (x 1,x 2))
    ∃R>0,∀β∈Ioo (0:ℝ) 1,∀j:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈Metric.closedBall p R,
         ‖iteratedFDeriv ℝ j (U ε) x‖≤c*ε^β)→
 ∃b δ:ℝ,0<δ ∧ Real.exp (-b)≤δ ∧ ∃ k l:OpenPartialHomeomorph Q (ℝ×C),
 k.target=Ioi b×ˢ(univ:Set C) ∧ l.target=Ioi b×ˢ(univ:Set C) ∧ l.source=k.source ∧
 (k:Q→ℝ×C)=(e:Q→ℝ×C) ∧ (k.symm:ℝ×C→Q)=(e.symm:ℝ×C→Q) ∧ k.source=e.source∩e ⁻¹' (Ioi b×ˢ(univ:Set C)) ∧
 ContMDiffOn CutModel CI ∞ k k.source ∧ ContMDiffOn CI CutModel ∞ k.symm k.target ∧
 ContMDiffOn CutModel CI ∞ l l.source ∧ ContMDiffOn CI CutModel ∞ l.symm l.target ∧
 (∀d>b,∀θ:C,let p:=head.J (head.Γ θ*Real.exp (-d)) (-Real.exp d,head.Φ (θ,d))
   ∃hp:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,hp⟩ ∧ time p=0) ∧
 let G:=fun (r t:ℝ)(θ:C)=>let y:=head.Φ (θ,-Real.log r);head.J (head.Γ y*r) (t-1/r,y)
 let graphTime:=fun q=>orientedStationaryTime head.up (time (σ q).val)
 (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime head.up v) (rot.eval (orientedStationaryTime head.up v) θ)=H.flow.eval v (G r t θ)) ∧
 (∀q∈k.source,l q=((k q).1,head.Φ (rot.eval (graphTime q) (k q).2,Real.exp (-(k q).1)*graphTime q))) ∧
 (∀q∈l.source,h (l q)=graphTime q) ∧
 ∀(i:C)(K:Set Ω)(a₀ a₁:ℝ), IsCompact K→K⊆(chartAt Ω i).target→0<a₀→a₀<a₁→
 ∀ee:ℝ→OpenPartialHomeomorph Q W,
 (∀n,(ee n).source={q|q∈l.source ∧ (l q).2∈(chartAt Ω i).source} ∧
  (ee n).target=originalCylinderAxisCL ⁻¹' (Ioo 0 (Real.exp (n-b))×ˢ(chartAt Ω i).target) ∧
  ContMDiffOn CutModel CutModel ∞ (ee n) (ee n).source ∧ ContMDiffOn CutModel CutModel ∞ (ee n).symm (ee n).target ∧
  ∀x∈(ee n).target,l ((ee n).symm x)=(n-Real.log (x 0),(chartAt Ω i).symm (originalCylinderAxisCL x).2))→
 let K₀:=originalCylinderAxisCL ⁻¹' (Icc a₀ a₁×ˢK)
 let v:=fun n x=>Real.exp (-n)*graphTime ((ee n).symm x)
 TendstoUniformlyOn v (fun _=>0) atTop K₀ ∧
 ∃J≥0,∀ᶠ n in atTop,∀x∈K₀,DifferentiableAt ℝ (v n) x ∧ DifferentiableAt ℝ (fderiv ℝ (v n)) x ∧
  ‖fderiv ℝ (fderiv ℝ (v n)) x‖≤J ∧
   ∀i,let p:=fun y=>normCutSpatialPartial (v n) y i;
   |p x|≤J ∧ ∀j,|normCutSpatialPartial p x j|≤J:=by
 classical
 intro sign rad f b₀ b₀p h hs forward back rate
 let b:=max b₀ (-Real.log head.d)+1
 have high:b₀<b:=(le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
 have dl:-Real.log head.d<b:=(le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
 have small:Real.exp (-b)≤head.d:=by
   have q:(-b)<Real.log head.d:=by linarith only [dl]
   simpa only [Real.exp_log head.dp] using (Real.exp_lt_exp.mpr q).le
 let Z:=Ioi b×ˢ(univ:Set C)
 have room:Z⊆e.target:=by
   rw [target];exact fun _ hx=>⟨(((le_max_left _ _).trans_lt b₀p).trans high).trans hx.1,mem_univ _⟩
 have zz:Z⊆Ioi b₀×ˢ(univ:Set C):=fun _ hx=>⟨high.trans hx.1,mem_univ _⟩
 have fs:ContMDiffOn CI RModel ∞ f Z:=contMDiffOn_const.mul (sw.comp_contMDiffOn (ei.mono room))
 have hs':ContMDiffOn CI RModel ∞ h Z:=hs.mono zz
 obtain ⟨g,gs,gt,gf,gi,ss,si,fg,_⟩:=
   c30rTod6_the_same_original_roof_and_its_two_true_angle_reads_give_one_smooth_bijective_fixed_alpha_end_chart
    rot head.Φ b f h head.rS head.φS head.φ₀ head.φa fs hs' (forward.mono zz)
     (fun x hx=>(back x.1 (high.trans hx.1) x.2).symm)
 obtain ⟨k,l,kt,lt,ls,kf,ki,lf,li,src,kS,kIS,lS,lIS,lh⟩:=
   c30rTod6_the_actual_zero_time_end_chart_and_its_same_fixed_alpha_relabel_cover_identical_physical_orbits_and_read_the_same_roof
     e b g f h ef ei room gs gt ss si fg
 refine ⟨b,head.d,head.dp,small,k,l,kt,lt,ls,kf,ki,src,kS,kIS,lS,lIS,?_,?_⟩
 · intro d db θ p
   let v:=N.product (0,e.symm (d,θ))
   have ve:v.val=p:=head.event d ((((le_max_right _ _).trans_lt b₀p).trans high).trans db) θ
   have hv:p∈H.outside:=ve ▸ v.property
   have here:(⟨p,hv⟩:H.actualOutsideOpen)=v:=Subtype.ext ve.symm
   have t₀:(0,e.symm (d,θ))=(time v.val,H.actualOrbitProjection v):=(N.product.symm_apply_apply _).symm.trans (clock v)
   exact ⟨hv,(congrFun ki (d,θ)).trans ((congrArg Prod.snd t₀).trans (congrArg H.actualOrbitProjection here.symm)),
     (congrArg time ve.symm).trans (congrArg Prod.fst t₀).symm⟩
 · intro G graphTime
   have os(v:ℝ):orientedStationaryTime head.up v=sign*v:=by cases k:head.up <;> simp [sign,orientedStationaryTime,k]
   have readTime(q:Q):graphTime q=sign*w q:=by
     have t:(w q,q)=(time (N.product (w q,q)).val,H.actualOrbitProjection (N.product (w q,q))):=
       (N.product.symm_apply_apply _).symm.trans (clock _)
     change orientedStationaryTime head.up (time (σ q).val)=_
     have value : time (N.product (w q,q)).val=w q := (congrArg Prod.fst t).symm
     rw [sectionRead,value,os]
   have qin(q:Q)(hq:q∈k.source):q∈e.source:=(src ▸ hq).1
   have fread(q:Q)(hq:q∈k.source):f (e q)=graphTime q:=by
     change sign*w (e.symm (e q))=graphTime q
     rw [e.left_inv (qin q hq),readTime]
   have sameRoof(q:Q)(hq:q∈l.source):h (l q)=graphTime q:=(lh q hq).trans (fread q (ls ▸ hq))
   refine ⟨?_,?_,sameRoof,?_⟩
   · intro r hr t v θ
     let y:=head.Φ (θ,-Real.log r)
     have inside:head.Γ y*r∈Ioo (0:ℝ) head.η:=⟨mul_pos (head.boundΓ y).1 hr.1,
       ((mul_le_mul_of_nonneg_right (head.boundΓ y).2 hr.1.le).trans_lt (mul_lt_mul_of_pos_left hr.2 head.Rp)).trans_le
         (by simpa only [mul_comm] using head.accepted)⟩
     dsimp only [G]
     rw [head.flight _ inside (t-1/r,y) v,←head.commute,head.invP,os]
     congr 2 <;> ring
   · intro q hq
     rw [congrFun lf q,Function.comp_apply,congrFun gf (e q),congrFun kf q]
     change ((e q).1,head.Φ (rot.eval (f (e q)) (e q).2,rad (e q).1*f (e q)))=_
     rw [fread q hq]
   · have gS:ContMDiffOn CutModel RModel ∞ graphTime l.source:=
       (((contMDiff_const (c:=sign)).mul sw).contMDiffOn).congr (fun q _=>readTime q)
     intro i K a₀ a₁ Kc inK a₀p ord ee charts
     exact c30rTod6_the_same_actual_uncut_extreme_roof_already_pays_both_buffered_native_height_jets_in_every_admissible_scaled_chart_of_its_own_marked_cylinder
       h b hs' rate l graphTime gS sameRoof i K a₀ a₁ Kc inK a₀p ord ee charts

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_the_same_original_extreme_Gaussian_zero_mark_and_actual_global_roof_pay_both_its_physical_logarithmic_charts_and_all_buffered_Dirac_height_rows

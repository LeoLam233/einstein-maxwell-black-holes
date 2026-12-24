import C30RTod6TheUncutExtremeHorizontalSectionItselfHasEveryTrueFixedAlphaSpatialJetAtAllSubcriticalRatesOnOneAngularBuffer
namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace Metric ContinuousLinearMap
open C30RSeatEnds Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)

private theorem commonRealRatioRadius6 {I:Type*}[Fintype I](v:I→ℝ)(vp:∀i,0<v i):
    ∃a>0,a≤1 ∧ ∀i,a≤v i:=by
  classical
  let k:=insert (1:ℝ) (Finset.univ.image v)
  have one:(1:ℝ)∈k:=Finset.mem_insert_self _ _
  have ne:k.Nonempty:=⟨1,one⟩
  let a:=k.min' ne
  have member:a∈k:=Finset.min'_mem _ _
  have positive:0<a:=by
    rcases Finset.mem_insert.mp member with h|h
    · rw [h];norm_num
    · obtain ⟨i,_,vi⟩:=Finset.mem_image.mp h
      rw [←vi];exact vp i
  exact ⟨a,positive,Finset.min'_le _ _ one,
     fun i=>Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ i)))⟩

private theorem samePrescribedRatioCompactJetPrice6 {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    (g:SM→Y)(U K:Set SM)(o:IsOpen U)(kc:IsCompact K)(sub:K⊆U)(sm:ContDiffOn ℝ ∞ g U)(n:ℕ):
    ∃b≥1,∀i:ℕ,i≤n→∀x∈K,‖iteratedFDeriv ℝ i g x‖≤b:=by
  have ex(i:Fin (n+1)):∃C≥0,∀x∈K,‖iteratedFDeriv ℝ i.val g x‖≤C:=by
    have cc:=((ContinuousOn.continuousOn_iteratedFDeriv sm o (by simp : (i.val:ℕ∞ω)≤∞)).norm).mono sub
    obtain ⟨C,bd⟩:=kc.bddAbove_image cc
    exact ⟨max C 0,le_max_right _ _,fun x hx=>(bd (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose C Cp pay using ex
  refine ⟨1+∑i,C i,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>Cp i)),?_⟩
  intro j hj x hx
  let i:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
  exact (pay i x hx).trans ((Finset.single_le_sum (fun k _=>Cp k) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

private theorem sameRatioWeightedAllThreeJets6 {ι:Type*}
    (f:ι→SM→ℝ)(Ψ:SM→SM)(w:SM→ℝ)(U V K L:Set SM)
    (Uo:IsOpen U)(Vo:IsOpen V)(Kc:IsCompact K)(KU:K⊆U)
    (sm:ContDiffOn ℝ ∞ Ψ U)(ws:ContDiffOn ℝ ∞ w U)
    (uv:MapsTo Ψ U V)(kl:MapsTo Ψ K L)(p:ι→ℝ)(pp:∀e,0≤p e)
    (fs:∀e,ContDiffOn ℝ ∞ (f e) V)(n:ℕ)
    (paid:∀i:ℕ,i≤n→∃b≥0,∀e y,y∈L→‖iteratedFDeriv ℝ i (f e) y‖≤b*p e):
    ∃B≥0,∀e x,x∈K→‖iteratedFDeriv ℝ n (fun y=>w y*f e (Ψ y)) x‖≤B*p e:=by
  obtain ⟨D,D1,Dp⟩:=samePrescribedRatioCompactJetPrice6 Ψ U K Uo Kc KU sm n
  obtain ⟨A,A1,Ap⟩:=samePrescribedRatioCompactJetPrice6 w U K Uo Kc KU ws n
  choose c cp cpay using (fun i:Fin (n+1)=>paid i.val (Nat.lt_succ_iff.mp i.isLt))
  let C:=∑i,c i
  have C0:0≤C:=Finset.sum_nonneg (fun i _=>cp i)
  let scale(j:ℕ):ℝ:=(j.factorial:ℝ)*C*D^j
  let B:=∑j∈Finset.range (n+1),((n.choose j:ℝ)*A)*scale (n-j)
  have D0:=zero_le_one.trans D1
  have A0:=zero_le_one.trans A1
  have spos(j:ℕ):0≤scale j:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _) C0) (pow_nonneg D0 _)
  refine ⟨B,Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) A0) (spos _)),?_⟩
  intro e x hx
  have xU:=KU hx
  have xV:=uv xU
  let F:=f e∘Ψ
  have sF:ContDiffOn ℝ ∞ F U:=(fs e).comp sm uv
  have wW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i w U x‖≤A:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((ws.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
    exact Ap i hi x hx
  have ψW(i:ℕ)(il : (1:ℕ) ≤ i)(hi:i≤n):‖iteratedFDerivWithin ℝ i Ψ U x‖≤D^i:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((sm.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
    exact (Dp i hi x hx).trans (by simpa only [pow_one] using (pow_le_pow_right₀ D1 il))
  have fW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i (f e) V (Ψ x)‖≤C*p e:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Vo.uniqueDiffOn (((fs e).contDiffAt (Vo.mem_nhds xV)).of_le (by simp)) xV]
    let j:Fin (n+1):=⟨i,Nat.lt_succ_of_le hi⟩
    exact (cpay j e (Ψ x) (kl hx)).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _=>cp k) (Finset.mem_univ j)) (pp e))
  have FW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i F U x‖≤scale i*p e:=by
    have bd:‖iteratedFDerivWithin ℝ i (f e∘Ψ) U x‖≤(i.factorial:ℝ)*(C*p e)*D^i:=
      norm_iteratedFDerivWithin_comp_le (fs e) sm (by simp) Vo.uniqueDiffOn Uo.uniqueDiffOn uv xU
        (fun j hj=>fW j (hj.trans hi)) (fun j jl hj=>ψW j jl (hj.trans hi))
    exact bd.trans_eq (by dsimp only [scale];ring)
  have sw:ContDiffOn ℝ ∞ (fun y=>w y*F y) U:=ws.mul sF
  change ‖iteratedFDeriv ℝ n (fun y=>w y*F y) x‖≤B*p e
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((sw.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
  apply (norm_iteratedFDerivWithin_mul_le ws sF Uo.uniqueDiffOn xU (by simp : (n:ℕ∞ω)≤∞)).trans
  dsimp only [B]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j hj=>?_ )
  have h:j≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (wW j h) (Nat.cast_nonneg _))
    (FW _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) A0)).trans_eq (by ring)

/-- A genuine change of angular chart and a constant change of the
reference ratio preserve all physical rates; the scale in the incoming
estimate is t ε, rather than ε. -/
private theorem sameWindowReindexedSubcritical6
 (f g:ℝ→SM→ℝ)(Ψ:SM→SM)(U W K L:Set SM)(o:IsOpen U)(wo:IsOpen W)
 (kc:IsCompact K)(ku:K⊆U)(ps:ContDiffOn ℝ ∞ Ψ U)(uw:MapsTo Ψ U W)(kl:MapsTo Ψ K L)
 (t γ d:ℝ)(tp:0<t)(dp:0<d)
 (fs:∀ε∈Ioo (0:ℝ) d,ContDiffOn ℝ ∞ (f ε) W)
 (idn:∀ε>0,EqOn (g ε) (fun y=>t⁻¹ * f (t*ε) (Ψ y)) U)
 (price:∀j:ℕ,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀y∈L,‖iteratedFDeriv ℝ j (f ε) y‖≤C*ε^γ)
 (n:ℕ):∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀y∈K,‖iteratedFDeriv ℝ n (g ε) y‖≤C*ε^γ:=by
 classical
 choose c cp δ δp bound using fun j:Fin (n+1)=>price j.val
 obtain ⟨a,ap,_,aj⟩:=commonRealRatioRadius6 δ δp
 let η:=min a d/t
 have ηp:0<η:=div_pos (lt_min ap dp) tp
 let I:=Ioo (0:ℝ) η
 have et :∀e:I,t*e.val∈Ioo (0:ℝ) (min a d):=by
   intro e
   exact ⟨mul_pos tp e.property.1,by simpa only [mul_comm] using (lt_div_iff₀ tp).mp e.property.2⟩
 have smooth:∀e:I,ContDiffOn ℝ ∞ (f (t*e.val)) W:=fun e=>fs _ ⟨(et e).1,(et e).2.trans_le (min_le_right _ _)⟩
 have inB(j:ℕ)(hj:j≤n):∃C≥0,∀e:I,∀y∈L,‖iteratedFDeriv ℝ j (f (t*e.val)) y‖≤C*e.val^γ:=by
   let i:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
   refine ⟨c i*t^γ,mul_nonneg (cp i) (Real.rpow_nonneg tp.le _),?_⟩
   intro e y h
   have q:=bound i (t*e.val) ⟨(et e).1,((et e).2.trans_le (min_le_left _ _)).trans_le (aj i)⟩ y h
   rw [Real.mul_rpow tp.le e.property.1.le,←mul_assoc] at q
   exact q
 obtain ⟨C,Cp,pay⟩:=sameRatioWeightedAllThreeJets6 (fun e:I=>f (t*e.val)) Ψ (fun _=>t⁻¹) U W K L o wo kc ku ps contDiffOn_const uw kl (fun e:I=>e.val^γ) (fun e=>Real.rpow_nonneg e.property.1.le _) smooth n inB
 refine ⟨C,Cp,η,ηp,?_⟩
 intro ε eps y hy
 have same : g ε =ᶠ[𝓝 y] (fun x=>t⁻¹ * f (t*ε) (Ψ x)) :=
   (o.eventually_mem (ku hy)).mono fun x hx=>idn ε eps.1 hx
 rw [(same.iteratedFDeriv ℝ n).eq_of_nhds]
 exact pay (⟨ε,eps⟩:I) y hy

private def actualRatioThreeCoordinates6 : SM ≃L[ℝ] ℝ×Ω :=
  (show SM ≃ₗ[ℝ] ℝ×Ω from
   {toFun:=fun x=>(x 0,(x 1,x 2))
    invFun:=fun y=>WithLp.toLp 2 ![y.1,y.2.1,y.2.2]
    left_inv:=by intro x;apply PiLp.ext;intro i;fin_cases i <;> rfl
    right_inv:=by rintro ⟨a,b,c⟩;rfl
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}).toContinuousLinearEquiv

private theorem sameFixedAlphaRoofTrueScaledSmooth6
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 (a:OpenPartialHomeomorph C Ω)(h:ℝ×C→ℝ)(b:ℝ)
 (ks:ContMDiffOn I₂ I₂ ∞ a.symm a.target)(hs:ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi b×ˢ(univ:Set C)))
 (K:Set SM)(ep:ℝ)(pos:0<ep)(inBox:∀x∈K,0<x 0 ∧ b< -Real.log (ep*x 0) ∧ (x 1,x 2)∈a.target):
 ContDiffOn ℝ ∞ (fun x:SM=>ep*h (-Real.log (ep*x 0),a.symm (x 1,x 2))) K:=by
 let J:=actualRatioThreeCoordinates6
 let rad:SM→ℝ:=fun x=>(J x).1
 let ang:SM→Ω:=fun x=>(J x).2
 have rs:ContDiff ℝ ∞ rad:=contDiff_fst.comp J.contDiff
 have aas:ContDiff ℝ ∞ ang:=contDiff_snd.comp J.contDiff
 intro x hx
 have ok:=inBox x hx
 have prod₁:ContDiffAt ℝ ∞ (fun q=>ep*rad q) x:=contDiffAt_const.mul rs.contDiffAt
 have neglog:ContDiffAt ℝ ∞ (fun q=> -Real.log (ep*rad q)) x:=(prod₁.log (mul_pos pos ok.1).ne').neg
 have aa:ContMDiffAt CutModel I₂ ∞ ang x:=contMDiffAt_iff_contDiffAt.mpr aas.contDiffAt
 have ga:ContMDiffAt CutModel I₂ ∞ (fun y=>a.symm (ang y)) x:=
   (ks.contMDiffAt (a.open_target.mem_nhds ok.2.2)).comp x aa
 have pair:ContMDiffAt CutModel (RModel.prod I₂) ∞ (fun q=>(-Real.log (ep*rad q),a.symm (ang q))) x:=
   (contMDiffAt_iff_contDiffAt.mpr neglog).prodMk ga
 have inner:ContMDiffAt CutModel RModel ∞ (fun q=>h (-Real.log (ep*rad q),a.symm (ang q))) x:=
   (hs.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (-Real.log (ep*rad x),a.symm (ang x))∈Ioi b ×ˢ (univ:Set C) from ⟨ok.2.1,mem_univ _⟩))).comp x pair
 exact (contDiffAt_const.mul (contMDiffAt_iff_contDiffAt.mp inner)).contDiffWithinAt

/-- Rates measured at ratio one in each genuine angular chart control the
same physical graph in any prescribed receiving chart, uniformly on every
compact set of positive ratios and interior angles. -/
theorem c30rTod6_every_prescribed_positive_ratio_and_angular_compact_of_the_same_extreme_roof_has_its_true_all_order_subcritical_estimates
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 (h:ℝ×C→ℝ)(b:ℝ)(hs:ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi b×ˢ(univ:Set C)))
 (paid:∀i:C,let a:=chartAt Ω i
    let p:=c30rTod5ExtremeRatioOneSpatialFoot (a i)
    let f:=fun ε (x:SM)=>ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))
    ∃R>0,∀σ∈Ioo (0:ℝ) 1,∀j:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p R,
        ‖iteratedFDeriv ℝ j (f ε) x‖≤c*ε^σ)
 (k:OpenPartialHomeomorph C Ω)(ks:ContMDiffOn I₂ I₂ ∞ k.symm k.target)
 (K:Set SM)(kc:IsCompact K)(inside:∀x∈K,0<x 0 ∧ (x 1,x 2)∈k.target)
 (σ:ℝ)(sg:σ∈Ioo (0:ℝ) 1)(n:ℕ):
 let g:=fun ε (x:SM)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
 ∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈K,‖iteratedFDeriv ℝ n (g ε) x‖≤c*ε^σ:=by
 classical
 intro g
 let J:=actualRatioThreeCoordinates6
 let rr:=fun x:SM=>(J x).1
 let aa:=fun x:SM=>(J x).2
 have rs:ContDiff ℝ ∞ rr:=contDiff_fst.comp J.contDiff
 have aas:ContDiff ℝ ∞ aa:=contDiff_snd.comp J.contDiff
 have around(z:↥K):∃r>0,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈ball z.val r,‖iteratedFDeriv ℝ n (g ε) x‖≤c*ε^σ:=by
   let t:=rr z.val
   have tp:0<t:=(inside z z.property).1
   let y:=k.symm (aa z.val)
   let a:=chartAt Ω y
   let p:=c30rTod5ExtremeRatioOneSpatialFoot (a y)
   let ang:=k.symm.trans a
   let f:=fun ε (x:SM)=>ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))
   let ψ:=fun x:SM=>J.symm (rr x/t,ang (aa x))
   let U:=aa ⁻¹' ang.source
   let W:=rr ⁻¹' Ioo (0:ℝ) 2 ∩ aa ⁻¹' a.target
   have wo:IsOpen W:=(isOpen_Ioo.preimage rs.continuous).inter (a.open_target.preimage aas.continuous)
   have uo:IsOpen U:=ang.open_source.preimage aas.continuous
   have yz:y∈a.source:=mem_chart_source Ω y
   have uz:z.val∈U:=⟨(inside z z.property).2,yz⟩
   have aS:ContMDiffOn I₂ I₂ ∞ a a.source:=contMDiffOn_chart (I:=I₂) (n:=∞) (x:=y)
   have sh:ContDiffOn ℝ ∞ ang ang.source:=by
     apply contMDiffOn_iff_contDiffOn.mp
     intro v hv
     exact ((aS.contMDiffAt (a.open_source.mem_nhds hv.2)).comp v (ks.contMDiffAt (k.open_target.mem_nhds hv.1))).contMDiffWithinAt
   have ps:ContDiffOn ℝ ∞ ψ U:=by
     intro x hx
     exact (J.symm.contDiff.contDiffAt.comp x ((rs.contDiffAt.div_const t).prodMk
       ((sh.contDiffAt (ang.open_source.mem_nhds hx)).comp x aas.contDiffAt))).contDiffWithinAt
   have coords:=c30rTod5_the_ratio_one_spatial_foot_reads_the_original_radial_and_angular_columns (a y)
   have same:ψ z.val=p:=by
     apply J.injective
     change J (J.symm (t/t,ang (aa z.val)))=(p 0,(p 1,p 2))
     rw [J.apply_symm_apply,div_self tp.ne',coords.1,coords.2]
     rfl
   have pw:p∈W:=by
     change ((p 0)∈Ioo (0:ℝ) 2) ∧ (p 1,p 2)∈a.target
     rw [coords.1,coords.2]
     exact ⟨by norm_num, a.map_source yz⟩
   obtain ⟨R,Rp,loc⟩:=paid y
   have nz:U ∩ ψ ⁻¹' (W ∩ ball p R)∈𝓝 z.val:=by
     have nt : W ∩ ball p R ∈𝓝 (ψ z.val) := by
       rw [same]
       exact (wo.inter isOpen_ball).mem_nhds ⟨pw,mem_ball_self Rp⟩
     exact inter_mem (uo.mem_nhds uz) ((ps.continuousOn.continuousAt (uo.mem_nhds uz)).preimage_mem_nhds nt)
   obtain ⟨ρ,ρp,neighborhood⟩:=Metric.mem_nhds_iff.mp nz
   let d:=Real.exp (-b)/2
   have dp:0<d:=half_pos (Real.exp_pos _)
   have fs:∀ep∈Ioo (0:ℝ) d,ContDiffOn ℝ ∞ (f ep) W:=by
     intro ep ep0
     apply sameFixedAlphaRoofTrueScaledSmooth6 a h b (contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=y)) hs W ep ep0.1
     intro x xw
     have xp:0<x 0:=xw.1.1
     have xt:x 0<2:=xw.1.2
     have small:ep*x 0<Real.exp (-b):=(mul_lt_mul_of_pos_left xt ep0.1).trans ((lt_div_iff₀ (by norm_num : 0<(2:ℝ))).mp ep0.2)
     have log:= (Real.log_lt_iff_lt_exp (mul_pos ep0.1 xp)).mpr small
     exact ⟨xp,by linarith only [log],xw.2⟩
   have idn:∀ε>0,EqOn (g ε) (fun x=>t⁻¹*f (t*ε) (ψ x)) (ball z.val ρ):=by
     intro ε _ x hx
     have aux:= (neighborhood hx).1
     have rd:(t*ε)*(rr x/t)=ε*rr x:=by field_simp [tp.ne'] <;> ring
     have ac:a.symm (ang (aa x))=k.symm (aa x):=a.left_inv aux.2
     change ε*h (-Real.log (ε*rr x),k.symm (aa x))=
       t⁻¹*((t*ε)*h (-Real.log ((t*ε)*(J (J.symm (rr x/t,ang (aa x)))).1),a.symm (J (J.symm (rr x/t,ang (aa x)))).2))
     rw [J.apply_symm_apply,rd,ac]
     field_simp [tp.ne'] <;> ring
   have small:closedBall z.val (ρ/2)⊆ball z.val ρ:=closedBall_subset_ball (half_lt_self ρp)
   obtain ⟨c,cp,δ,δp,all⟩:=sameWindowReindexedSubcritical6 f g ψ (ball z.val ρ) W (closedBall z.val (ρ/2)) (closedBall p R) isOpen_ball wo
     (isCompact_closedBall _ _) small (ps.mono (fun x hx=>(neighborhood hx).1))
     (fun x hx=>(neighborhood hx).2.1) (fun x hx=>ball_subset_closedBall (neighborhood (small hx)).2.2) t σ d tp dp fs idn (loc σ sg) n
   exact ⟨ρ/2,half_pos ρp,c,cp,δ,δp,fun ε he x hx=>all ε he x (ball_subset_closedBall hx)⟩
 choose r rp c cp d dp price using around
 have covers:K⊆⋃z:↥K,ball z.val (r z):=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp _)⟩
 obtain ⟨I,cover⟩:=kc.elim_finite_subcover (fun z:↥K=>ball z.val (r z)) (fun _=>isOpen_ball) covers
 obtain ⟨δ,δp,_,all⟩:=commonRealRatioRadius6 (fun i:↥I=>d i.val) (fun i=>dp i.val)
 refine ⟨∑z∈I,c z,Finset.sum_nonneg (fun z _=>cp z),δ,δp,?_⟩
 intro ε he x hx
 obtain ⟨z,atZ⟩:=mem_iUnion.mp (cover hx)
 obtain ⟨hz,zx⟩:=mem_iUnion.mp atZ
 exact (price z ε ⟨he.1,he.2.trans_le (all ⟨z,hz⟩)⟩ x zx).trans
   (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun z _=>cp z) hz) (Real.rpow_nonneg he.1.le _))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_every_prescribed_positive_ratio_and_angular_compact_of_the_same_extreme_roof_has_its_true_all_order_subcritical_estimates

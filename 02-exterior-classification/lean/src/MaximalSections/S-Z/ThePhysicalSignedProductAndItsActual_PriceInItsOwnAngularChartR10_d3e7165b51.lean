import C30RTod5OneActualSignedInverseGermBecomesOneOpenBismoothRoomWithTheSameEntirePhysicalWriterR2
import C30RTod5OneActualSignedDoubleNormalInversePaysTheLocalOriginalBalancedDiagonalClockPriceR7
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace EMClassification.Tod4
open Set Function Filter Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "E" => C30RTod5BalancedNormalCoord
local notation "I₄" => 𝓘(ℝ,E)

variable {M S C:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace C] [ChartedSpace Ω C] [IsManifold I₂ ∞ C]

/-- The actual product uses the old angular chart, not a supplied
four-dimensional coordinate comparison. Its two normal derivatives
remain exactly the material columns; arbitrary native angular chart
derivatives are still tangent to the same positive screen. -/
theorem c30rTod5_an_actual_bismooth_signed_normal_product_supplies_true_balanced_diagonal_clock_prices_on_an_open_angular_neighbourhood
    (H:ClassificationInput (M:=M) (S:=S))
    (Y:Ω×C→M) (y₀:C) (t ρ:M→ℝ) (κ:ℝ) (kp:0<κ)
    (localRoom:∀ᶠ z:Ω×C in 𝓝 (0,y₀),∃G:OpenPartialHomeomorph (Ω×C) M,
      z∈G.source ∧ Y=ᶠ[𝓝 z] G ∧ ContMDiffAt (ModelWithCorners.prod I₂ I₂) STModel ∞ Y z ∧ ContMDiffAt STModel (ModelWithCorners.prod I₂ I₂) ∞ G.symm (Y z))
    (same:∀ᶠ z:Ω×C in 𝓝 (0,y₀),0<z.1.1→0<z.1.2→
      t (Y z)=(Real.log z.1.1-Real.log z.1.2)/(2*κ) ∧ ρ (Y z)=Real.sqrt (z.1.1*z.1.2))
    (k n:SpaceTimeModel) (A:Ω→L[ℝ]SpaceTimeModel)
    (jet:∀u v:Ω,(show SpaceTimeModel from mfderiv (ModelWithCorners.prod I₂ I₂) STModel Y (0,y₀) (u,v))=u.1 • k+u.2 • n+A v)
    (kk:H.g (Y (0,y₀)) k k=0) (nn:H.g (Y (0,y₀)) n n=0) (kn:0<H.g (Y (0,y₀)) k n)
    (fut:FutureCausal H.g H.timeDirection (Y (0,y₀)) k)
    (past:FutureCausal H.g H.timeDirection (Y (0,y₀)) (-n))
    (orth:∀v:Ω,H.g (Y (0,y₀)) (A v) k=0 ∧ H.g (Y (0,y₀)) (A v) n=0) :
    ∃ U:Set C,IsOpen U∧y₀∈U∧∃ v>0,∃ b>0,∃ D>0,
      ∀y∈U,∀r∈Ioo (0:ℝ) v,C30RTod5ActualMixedDiagonalPrice H t ρ b D (Y ((r,r),y)) := by
  classical
  let z₀:Ω×C:=(0,y₀)
  let e:=chartAt Ω y₀
  let S:OpenPartialHomeomorph (Ω×C) E:=
    ((OpenPartialHomeomorph.refl Ω).prod e).trans (Homeomorph.prodAssoc ℝ ℝ Ω).toOpenPartialHomeomorph
  let x₀:E:=S z₀
  let p:=Y z₀
  obtain ⟨G,O,Oo,zO,OG,GY,GS,GB⟩:=
    c30rTod5_a_neighbourhood_of_true_local_inverse_germs_gives_one_open_bismooth_restriction_of_the_original_writer
      (ModelWithCorners.prod I₂ I₂) STModel Y z₀ localRoom
  let F:OpenPartialHomeomorph E M:=S.symm.trans G
  let U₀:Set E:=S.target∩S.symm ⁻¹' O
  have SU:z₀∈S.source:=⟨⟨trivial,mem_chart_source _ _⟩,trivial⟩
  have eq:S.symm x₀=z₀:=S.left_inv SU
  have zE:x₀∈U₀:=⟨S.map_source SU,show S.symm x₀∈O from by rw [eq]; exact zO⟩
  have Uopen:IsOpen U₀:=S.symm.continuousOn.isOpen_inter_preimage S.open_target Oo
  have UF:U₀⊆F.source:=fun x hx=>⟨hx.1,OG hx.2⟩
  have fe:F x₀=p:=by
    change G (S.symm x₀)=Y z₀
    rw [eq]
    exact (GY zO).symm
  let P:E→Ω:=fun z=>(z.1,z.2.1)
  let Q:E→Ω:=fun z=>z.2.2
  let A₁:E→L[ℝ]Ω:=(ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω)))
  let A₂:E→L[ℝ]Ω:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  have Psm:ContMDiff I₄ I₂ ∞ P:=A₁.contDiff.contMDiff
  have Qsm:ContMDiff I₄ I₂ ∞ Q:=A₂.contDiff.contMDiff
  have pull(z:E)(hz:z∈S.target):ContMDiffAt I₄ (ModelWithCorners.prod I₂ I₂) ∞ S.symm z:=by
    have zz:Q z∈e.target:=hz.2.2
    have az:ContMDiffAt I₂ I₂ ∞ e.symm (Q z):=
      (contMDiffOn_chart_symm (I:=I₂) (x:=y₀)).contMDiffAt (e.open_target.mem_nhds zz)
    exact (Psm z).prodMk (az.comp z (Qsm z))
  have push(z:Ω×C)(hz:z∈S.source):ContMDiffAt (ModelWithCorners.prod I₂ I₂) I₄ ∞ S z:=by
    let L₀:=ModelWithCorners.prod I₂ I₂
    have ea:ContMDiffAt I₂ I₂ ∞ e z.2:=
      (contMDiffOn_chart (I:=I₂) (x:=y₀)).contMDiffAt (e.open_source.mem_nhds hz.1.2)
    have zr:ContMDiffAt L₀ I₂ ∞ (fun q:Ω×C=>q.1) z:=contMDiffAt_fst
    have za:ContMDiffAt L₀ RModel ∞ (fun q:Ω×C=>q.1.1) z:=
      ((contDiff_fst:ContDiff ℝ ∞ (fun u:Ω=>u.1)).contDiffAt.contMDiffAt).comp z zr
    have zb:ContMDiffAt L₀ RModel ∞ (fun q:Ω×C=>q.1.2) z:=
      ((contDiff_snd:ContDiff ℝ ∞ (fun u:Ω=>u.2)).contDiffAt.contMDiffAt).comp z zr
    have zc:ContMDiffAt L₀ I₂ ∞ (fun q:Ω×C=>e q.2) z:=ea.comp z contMDiffAt_snd
    have tail:ContMDiffAt L₀ 𝓘(ℝ,ℝ×Ω) ∞ (fun q:Ω×C=>(q.1.2,e q.2)) z:=
      (contMDiffAt_prod_module_iff _).2 ⟨zb,zc⟩
    change ContMDiffAt L₀ 𝓘(ℝ,ℝ×(ℝ×Ω)) ∞ (fun q:Ω×C=>(q.1.1,q.1.2,e q.2)) z
    exact (contMDiffAt_prod_module_iff _).2 ⟨za,tail⟩
  have smooth:ContMDiffOn I₄ STModel ∞ F U₀:=by
    intro z zU
    exact (((GS.contMDiffAt (Oo.mem_nhds zU.2)).comp z (pull z zU.1))).contMDiffWithinAt
  have inverse(z:E)(zU:z∈U₀):ContMDiffAt STModel I₄ ∞ F.symm (F z) := by
    let y:=S.symm z
    have Sy:y∈S.source:=S.map_target zU.1
    have a:ContMDiffAt STModel (ModelWithCorners.prod I₂ I₂) ∞ G.symm (G y):=GB y zU.2
    have q:G.symm (G y)=y:=G.left_inv (OG zU.2)
    have P':ContMDiffAt (ModelWithCorners.prod I₂ I₂) I₄ ∞ S (G.symm (G y)):=q.symm ▸ push y Sy
    exact P'.comp (G y) a
  have hP:F x₀∈(extChartAt STModel p).source:=by rw [fe];exact mem_extChartAt_source p
  have Fcen:∀ᶠ z:E in 𝓝 x₀,F z∈(extChartAt STModel p).source:=
    (F.continuousAt (UF zE)).eventually ((isOpen_extChartAt_source p).mem_nhds hP)
  have sameX:∀ᶠ z:E in 𝓝 x₀, ((0:ℝ)<z.1→0<z.2.1→
      t (F z)=(Real.log z.1-Real.log z.2.1)/(2*κ) ∧ ρ (F z)=Real.sqrt (z.1*z.2.1)):=by
    have f:Tendsto S.symm (𝓝 x₀) (𝓝 z₀):=eq ▸ (S.symm.continuousAt zE.1).tendsto
    filter_upwards [f.eventually same,Uopen.mem_nhds zE] with z h zU a b
    change t (G (S.symm z))=_ ∧ ρ (G (S.symm z))=_
    rw [←GY zU.2]
    exact h a b
  let B₀:Set E:={z|z∈U₀∧F z∈(extChartAt STModel p).source∧
    (0<z.1→0<z.2.1→t (F z)=(Real.log z.1-Real.log z.2.1)/(2*κ)∧
      ρ (F z)=Real.sqrt (z.1*z.2.1))}
  have hB₀:B₀∈𝓝 x₀:=by
    filter_upwards [Uopen.mem_nhds zE,Fcen,sameX] with z zU zF h
    exact ⟨zU,zF,h⟩
  obtain ⟨V,Vin,Vo,Vx⟩:=mem_nhds_iff.mp hB₀
  have VU:V⊆U₀:=fun x hx=>(Vin hx).1
  have tg : ContMDiffAt I₄ (ModelWithCorners.prod I₂ I₂) ∞ S.symm x₀:=pull x₀ zE.1
  let DA:E→L[ℝ]Ω:=mfderiv I₄ I₂ (fun z:E=>e.symm (Q z)) x₀
  let DF:E→L[ℝ]SpaceTimeModel:=mfderiv I₄ STModel F x₀
  let DM:(Ω×C)→(Ω×Ω)→L[ℝ]SpaceTimeModel:=fun z=>mfderiv (ModelWithCorners.prod I₂ I₂) STModel G z
  let DY:(Ω×Ω)→L[ℝ]SpaceTimeModel:=mfderiv (ModelWithCorners.prod I₂ I₂) STModel Y z₀
  let DS:E→L[ℝ](Ω×Ω):=mfderiv I₄ (ModelWithCorners.prod I₂ I₂) S.symm x₀
  let DQ:E→L[ℝ]Ω:=mfderiv I₄ I₂ Q x₀
  let DAng:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e.symm (Q x₀)
  have ce:Q x₀∈e.target:=zE.1.2.2
  have qsm:ContMDiffAt I₂ I₂ ∞ e.symm (Q x₀):=
    (contMDiffOn_chart_symm (I:=I₂) (x:=y₀)).contMDiffAt (e.open_target.mem_nhds ce)
  have qG:MDifferentiableAt I₄ I₂ (fun z:E=>e.symm (Q z)) x₀:=
    (qsm.comp x₀ (Qsm x₀)).mdifferentiableAt (by simp)
  have DQr:DQ=A₂:=mfderiv_eq_fderiv.trans A₂.hasFDerivAt.fderiv
  have DAr:DA=DAng.comp A₂:=by
    have q:=mfderiv_comp x₀ (qsm.mdifferentiableAt (by simp)) ((Qsm x₀).mdifferentiableAt (by simp))
    change DA=DAng.comp DQ at q
    exact q.trans (congrArg DAng.comp DQr)
  have DSr:DS=A₁.prod DA:=by
    let DP:E→L[ℝ]Ω:=mfderiv I₄ I₂ P x₀
    have dc:DP=A₁:=mfderiv_eq_fderiv.trans A₁.hasFDerivAt.fderiv
    have h:=mfderiv_prodMk ((Psm x₀).mdifferentiableAt (by simp)) qG
    change DS=DP.prod DA at h
    exact h.trans (congrArg (fun f:E→L[ℝ]Ω=>f.prod DA) dc)
  have DMr:DM (S.symm x₀)=DY:=by
    rw [eq]
    have eqG:G=ᶠ[𝓝 z₀]Y:=by
      filter_upwards [Oo.mem_nhds zO] with x hx
      exact (GY hx).symm
    have dG:=eqG.mfderiv_eq (I:=ModelWithCorners.prod I₂ I₂) (I':=STModel)
    apply ContinuousLinearMap.ext
    intro u
    have du:=congrArg (fun f:(Ω×Ω)→L[ℝ]SpaceTimeModel=>f u) dG
    exact du
  have DFr:DF=DY.comp (A₁.prod DA):=by
    have jG:MDifferentiableAt (ModelWithCorners.prod I₂ I₂) STModel G (S.symm x₀):=
      (GS.contMDiffAt (Oo.mem_nhds zE.2)).mdifferentiableAt (by simp)
    have j:=mfderiv_comp x₀ jG (tg.mdifferentiableAt (by simp))
    change DF=(DM (S.symm x₀)).comp DS at j
    exact j.trans (by rw [DMr,DSr])
  have wholej(u:E):DF u=u.1 • k+u.2.1 • n + A (DA u):=by
    calc
      _ = DY ((u.1,u.2.1),DA u) :=
        congrArg (fun L:E→L[ℝ]SpaceTimeModel=>L u) DFr
      _ = _ := jet (u.1,u.2.1) (DA u)
  have DAA:DA (1,(0,0))=0:=by
    rw [DAr]
    change DAng 0=0
    exact map_zero DAng
  have DAB:DA (0,(1,0))=0:=by
    rw [DAr]
    change DAng 0=0
    exact map_zero DAng
  have axisA:DF (1,(0,0))=k:=by simpa [DAA] using wholej (1,(0,0))
  have axisB:DF (0,(1,0))=n:=by simpa [DAB] using wholej (0,(1,0))
  have screen(v:Ω):DF (0,(0,v))=A (DA (0,(0,v))):=by simpa using wholej (0,(0,v))
  have ax:
    H.g (F x₀) (DF (1,(0,0))) (DF (1,(0,0)))=0 ∧
    H.g (F x₀) (DF (0,(1,0))) (DF (0,(1,0)))=0 ∧
    0<H.g (F x₀) (DF (1,(0,0))) (DF (0,(1,0))) ∧
    FutureCausal H.g H.timeDirection (F x₀) (DF (1,(0,0))) ∧
    FutureCausal H.g H.timeDirection (F x₀) (-DF (0,(1,0))) ∧
    ∀v:Ω,H.g (F x₀) (DF (0,(0,v))) (DF (1,(0,0)))=0 ∧
      H.g (F x₀) (DF (0,(0,v))) (DF (0,(1,0)))=0 := by
    rw [axisA,axisB,fe]
    exact ⟨kk,nn,kn,fut,past,fun v=>by rw [screen]; exact orth _⟩
  obtain ⟨Z,Zo,xZ,ZV,b,bp,D,Dp,prices⟩:=
    c30rTod5_one_bismooth_actual_normal_room_at_the_old_axis_origin_gives_the_true_clock_price_on_an_open_balanced_diagonal
      H F V Vo (fun _ h=>UF (VU h)) x₀ Vx p κ kp
      (fun _ h=>(Vin h).2.1) (smooth.mono VU)
      (fun _ h=>inverse _ (VU h)) t ρ (fun _ h=>(Vin h).2.2) ax
  let f:ℝ×C→Ω×C:=fun z=>((z.1,z.1),z.2)
  have fc:Continuous f:=(continuous_fst.prodMk continuous_fst).prodMk continuous_snd
  have atf:f (0,y₀)=z₀:=rfl
  have tc:Tendsto (S∘f) (𝓝 (0,y₀)) (𝓝 x₀):=
    ((S.continuousAt SU).tendsto.comp (atf ▸ (fc.tendsto (0,y₀))))
  have all:∀ᶠ z:ℝ×C in 𝓝 (0,y₀),S (f z)∈Z ∧ f z∈S.source :=
    (tc.eventually (Zo.mem_nhds xZ)).and ((atf ▸ (fc.tendsto (0,y₀))).eventually (S.open_source.mem_nhds SU))
  obtain ⟨R,Q,RO,r0,QO,y0,inc⟩:=mem_nhds_prod_iff'.mp all
  obtain ⟨v,vp,vR⟩:=Metric.mem_nhds_iff.mp (RO.mem_nhds r0)
  refine ⟨Q,QO,y0,v,vp,b,bp,D,Dp,?_⟩
  intro y hy r hr
  have rb:r∈Metric.ball (0:ℝ) v:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1];exact hr.2
  obtain ⟨rz,src⟩:=inc (show (r,y)∈R×ˢQ from ⟨vR rb,hy⟩)
  have p:=prices (S (f (r,y))) rz r hr.1 rfl rfl
  have O':S.symm (S (f (r,y)))∈O:=(VU (ZV rz)).2
  change C30RTod5ActualMixedDiagonalPrice H t ρ b D (G (S.symm (S (f (r,y))))) at p
  rw [←GY O',S.left_inv src] at p
  exact p

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_an_actual_bismooth_signed_normal_product_supplies_true_balanced_diagonal_clock_prices_on_an_open_angular_neighbourhood

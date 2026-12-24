import C30RSeatEndsTheTrueClosedGaussianAxisAtAnAttainedCornerRecoversTheOtherPhysicalNullCoordinateAndAFourDimensionalInverseFromOnlyItsOwnOneSidedScreenAndRadialPricesR4
import C30RSeatEndsTheSameNormalizedR20MissingArmHasAnActualSmoothSignedPhysicalAxisAtEveryAttainedMaterialLabelWithTheExactOldSpacetimeFootAndAllSignedAffineReadingsR5
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "Ω" => (ℝ×ℝ)
local notation "E₀" => (ℝ×Ω)
local notation "IΩ" => 𝓘(ℝ,Ω)
local notation "I₀" => 𝓘(ℝ,E₀)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold IΩ ∞ C]

/-- Work on the native angular chart of the very same original logarithmic
Gaussian immersion (V,N). Its old canonical flight with (r,v)=(κAB/2,log A/κ)
has an actual smooth four-dimensional inverse at every genuinely attained
zero of the A axis, obtained BEFORE identifying the abstract new collar.
The angular change used below is only the native chart of the original
screen, never the A-dependent angular part of a section map. -/
theorem every_attained_material_axis_of_a_true_logarithmic_arm_supplies_the_inverse_of_its_own_positive_Gaussian_quadrant_in_the_original_spacetime
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w))
    (γ:C→Ω→L[ℝ]Ω→L[ℝ]ℝ)(κ:ℝ)(kp:0<κ)(y:C)(F:E₀→M):
    let I:=RModel.prod IΩ;let J₀:=mfderiv I STModel V
    let c:=chartAt Ω y;let b:=c y;let x:E₀:=(0,b);let p:=F x;let e:=extChartAt STModel p
    let Z:=fun z:E₀=>(Real.log z.1/κ,c.symm z.2)
    ContMDiff I STModel ∞ V→
    (∀w u v,H.g (V w) (J₀ w u) (J₀ w v)=γ w.2 u.2 v.2)→
    (∀w u,u≠0→0<γ w u u)→
    (∀w,H.g (V w) (J₀ w (1,0)) (N w)=1 ∧ (∀v:Ω,H.g (V w) (J₀ w (0,v)) (N w)=0) ∧ H.g (V w) (N w) (N w)=0)→
    (∀ᶠ z in 𝓝 x,ContMDiffAt I₀ STModel ∞ F z ∧ (0<z.1→F z=V (Z z)))→
    fderiv ℝ (e∘F) x (1,0)≠0→
    ∃W:(z:E₀)→TVec (F z),let j:=fun z:ℝ×E₀=>H.actualExpBase (F z.2,z.1 • W z.2)
      (∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ (fun w=>chartForward p (F w) (W w)) z ∧
         (0<z.1→W z=(κ*z.1/2) • N (Z z))) ∧
      (∃U:Set (ℝ×E₀),IsOpen U ∧ ((0:ℝ),x)∈U ∧
        (∀z∈U,j z∈e.source ∧ ContMDiffAt 𝓘(ℝ,ℝ×E₀) STModel ∞ j z) ∧
        (∀z∈U,0<z.2.1→j z=H.actualExpBase (V (Z z.2),(κ*z.2.1*z.1/2) • N (Z z.2)))) ∧
      ∃J:OpenPartialHomeomorph (ℝ×E₀) SpaceTimeModel,(0,x)∈J.source ∧ e (F x)∈J.target ∧
        (∀u,J u=e (j u)) ∧ J.symm (e (F x))=(0,x) ∧ ContDiffAt ℝ ∞ J.symm (e (F x)) ∧
        (∀ᶠ z in 𝓝 ((0:ℝ),x),J.symm (e (j z))=z) ∧ ∀ᶠ w in 𝓝 (e (F x)),e (j (J.symm w))=w:=by
  classical
  intro I J₀ c b x p e Z smooth metric pos normal Fs kn
  let D:=fderiv ℝ (e∘F)
  let G:=fun z:E₀=>chartB (coordTensor H.g p) (e (F z))
  let L:Ω→Ω→L[ℝ]Ω:=fun a=>mfderiv IΩ IΩ c.symm a
  let β:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ:=fun a=>(ContinuousLinearMap.precomp ℝ (L a)).comp ((γ (c.symm a)).comp (L a))
  let n:=fun z:E₀=>(κ*z.1/2) • N (Z z)
  have src:y∈c.source:=mem_chart_source Ω y
  have trg:b∈c.target:=c.map_source src
  have hL:Injective (L b):=by
    have go:ContMDiffAt IΩ IΩ ∞ c.symm b:=(contMDiffOn_chart_symm (I:=IΩ) (x:=y)).contMDiffAt (c.open_target.mem_nhds trg)
    have bk:ContMDiffAt IΩ IΩ ∞ c (c.symm b):=(contMDiffOn_chart (I:=IΩ) (x:=y)).contMDiffAt (c.open_source.mem_nhds (c.map_target trg))
    have eq:(c∘c.symm)=ᶠ[𝓝 b]id:=by
      filter_upwards [c.open_target.mem_nhds trg] with t ht
      exact c.right_inv ht
    have val:=eq.mfderiv_eq (I:=IΩ) (I':=IΩ)
    rw [mfderiv_comp b (bk.mdifferentiableAt (by decide)) (go.mdifferentiableAt (by decide)),mfderiv_id] at val
    have back(v:Ω):mfderiv IΩ IΩ c (c.symm b) (L b v)=v:=DFunLike.congr_fun val v
    exact fun u v eq=>(back u).symm.trans ((congrArg (mfderiv IΩ IΩ c (c.symm b)) eq).trans (back v))
  have positive(u:Ω)(nz:u≠0):0<β b u u:=pos (c.symm b) (L b u) (fun z=>nz (hL (z.trans (L b).map_zero.symm)))
  have slice(w:ℝ×C)(t:E₀):H.g (V w) (J₀ w t) (N w)=t.1:=by
    have de:t=t.1 • ((1,0):E₀)+(0,t.2):=by
      apply Prod.ext
      · change t.1=t.1*1+0;ring
      · change t.2=t.1 • (0:Ω)+t.2;rw [smul_zero,zero_add]
    let bg:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (V w)
    let jg:E₀→L[ℝ]SpaceTimeModel:=J₀ w
    let ne:SpaceTimeModel:=N w
    let m:E₀→L[ℝ]ℝ:=(bg.flip ne).comp jg
    have a:m (1,0)=1:=(normal w).1
    have bt:m (0,t.2)=0:=(normal w).2.1 t.2
    change m t=t.1
    calc
      _=m (t.1 • ((1,0):E₀)+(0,t.2)):=congrArg m de
      _=t.1:=by rw [map_add,map_smul,a,bt,smul_eq_mul,mul_one,add_zero]
  have here:F x∈e.source:=mem_extChartAt_source _
  have ambient:∀ᶠ z in 𝓝 x,F z∈e.source:=Fs.self_of_nhds.1.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds here)
  have ang:∀ᶠ z:E₀ in 𝓝 x,z.2∈c.target:=continuous_snd.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds trg)
  obtain ⟨O,price,oo,ox⟩:=mem_nhds_iff.mp (Fs.and (ambient.and ang))
  have old:∀ᶠ z in 𝓝 x,0<z.1→ (∀u v:E₀,G z (D z u) (D z v)=β z.2 u.2 v.2) ∧
      (∀u:E₀,G z (D z u) (chartForward p (F z) (n z))=u.1/2) ∧
      G z (chartForward p (F z) (n z)) (chartForward p (F z) (n z))=0:=by
    filter_upwards [oo.mem_nhds ox] with z oz
    intro hp
    let f:E₀→ℝ:=fun s=>Real.log s.1/κ
    let h:E₀→C:=fun s=>c.symm s.2
    let a:=z.1⁻¹/κ
    have fp:HasDerivAt (fun t:ℝ=>Real.log t/κ) a z.1:=(Real.hasDerivAt_log hp.ne').div_const κ
    have ff:HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ Ω) z:=fp.comp_hasFDerivAt z (hasFDerivAt_fst : HasFDerivAt (Prod.fst:E₀→ℝ) (ContinuousLinearMap.fst ℝ ℝ Ω) z)
    have fmd:MDifferentiableAt I₀ RModel f z:=mdifferentiableAt_iff_differentiableAt.mpr ff.differentiableAt
    have hs:ContMDiffAt IΩ IΩ ∞ c.symm z.2:=(contMDiffOn_chart_symm (I:=IΩ) (x:=y)).contMDiffAt (c.open_target.mem_nhds (price oz).2.2)
    have snd:ContMDiffAt I₀ IΩ ∞ (Prod.snd:E₀→Ω) z:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have hmd:MDifferentiableAt I₀ IΩ h z:=(hs.comp z snd).mdifferentiableAt (by decide)
    have zm:MDifferentiableAt I₀ I Z z:=fmd.prodMk hmd
    have exactZ(u:E₀):mfderiv I₀ I Z z u=(a*u.1,L z.2 u.2):=by
      have eq:=mfderiv_prodMk fmd hmd
      have α:mfderiv I₀ RModel f z u=a*u.1:=by rw [mfderiv_eq_fderiv,ff.fderiv];rfl
      have sd:mfderiv I₀ IΩ (Prod.snd:E₀→Ω) z u=u.2:=by rw [mfderiv_eq_fderiv,fderiv_snd];rfl
      have q:=mfderiv_comp_apply (I:=I₀) (I':=IΩ) (I'':=IΩ) (f:=Prod.snd) (g:=(c.symm:Ω→C)) z
        (hs.mdifferentiableAt (by decide)) (snd.mdifferentiableAt (by decide)) u
      exact (DFunLike.congr_fun eq u).trans (Prod.ext α (q.trans (congrArg (L z.2) sd)))
    have sid:= (price oz).1.2 hp
    have ev:F=ᶠ[𝓝 z]V∘Z:=by
      filter_upwards [oo.mem_nhds oz,(isOpen_lt continuous_const (continuous_fst:Continuous (@Prod.fst ℝ Ω))).mem_nhds hp] with u uv pu
      exact (price uv).1.2 pu
    have source:V (Z z)∈e.source:=sid ▸ (price oz).2.1
    have es:ContMDiffAt STModel STModel ∞ e (V (Z z)):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using source)
    have vs:MDifferentiableAt I STModel V (Z z):=smooth.mdifferentiable (by decide) _
    let payload:E₀→TVec (V (Z z)):=fun u=>J₀ (Z z) (a*u.1,L z.2 u.2)
    have deriv(u:E₀):D z u=chartForward p (V (Z z)) (payload u):=by
      have eq:mfderiv I₀ STModel F z u=payload u:=
        (DFunLike.congr_fun (ev.mfderiv_eq (I:=I₀) (I':=STModel)) u).trans
          ((mfderiv_comp_apply z vs zm u).trans (congrArg (J₀ (Z z)) (exactZ u)))
      have ed:=mfderiv_comp_apply (I:=I₀) (I':=STModel) (I'':=STModel) (f:=F) (g:=e) z
        (sid.symm ▸ es.mdifferentiableAt (by decide)) ((price oz).1.1.mdifferentiableAt (by decide)) u
      rw [mfderiv_eq_fderiv] at ed
      exact ed.trans (by rw [eq,sid];rfl)
    have read(u v:TVec (V (Z z))):G z (chartForward p (V (Z z)) u) (chartForward p (V (Z z)) v)=H.g (V (Z z)) u v:=by
      change chartB (coordTensor H.g p) (e (F z)) _ _=_;rw [sid,chartB_read_at_source H.g p (V (Z z)) source,chartBackward_forward p _ source,chartBackward_forward p _ source]
    have α:κ*z.1/2*a=1/2:=by dsimp only [a];field_simp [kp.ne',hp.ne'] <;> ring
    have launch:chartForward p (F z) (n z)=chartForward p (V (Z z)) ((κ*z.1/2) • N (Z z)):=by change chartForward p (F z) ((κ*z.1/2) • N (Z z))=_;rw [sid]
    refine ⟨?_,?_,?_⟩
    · intro u v
      rw [deriv u,deriv v]
      exact (read (payload u) (payload v)).trans (metric (Z z) (a*u.1,L z.2 u.2) (a*v.1,L z.2 v.2))
    · intro u
      rw [deriv u,launch]
      refine (read (payload u) ((κ*z.1/2) • N (Z z))).trans ?_
      rw [map_smul,smul_eq_mul]
      change κ*z.1/2*H.g (V (Z z)) (J₀ (Z z) (a*u.1,L z.2 u.2)) (N (Z z))=u.1/2
      rw [slice];change κ*z.1/2*(a*u.1)=u.1/2;rw [←mul_assoc,α];ring
    · rw [launch]
      refine (read ((κ*z.1/2) • N (Z z)) ((κ*z.1/2) • N (Z z))).trans ?_
      simp only [map_smul,smul_apply,smul_eq_mul,(normal (Z z)).2.2,mul_zero]
  obtain ⟨W,germ,_,_,⟨U,uo,ux,values,flight⟩,inv⟩:=at_a_genuine_material_overlap_the_one_sided_true_logarithmic_launch_and_screen_determine_a_signed_spacetime_chart_using_the_original_B_flight H F b n β (Fs.mono (fun _ h=>h.1)) kn positive old
  use W
  refine ⟨germ,⟨U∩Prod.snd ⁻¹' O,uo.inter (oo.preimage continuous_snd),⟨ux,ox⟩,fun z hz=>values z hz.1,?_⟩,inv⟩
  intro z hz hp
  rw [flight z hz.1 hp]
  change H.actualExpBase (F z.2,z.1 • ((κ*z.2.1/2) • N (Z z.2)))=_
  rw [(price hz.2).1.2 hp,smul_smul,show z.1*(κ*z.2.1/2)=κ*z.2.1*z.1/2 by ring]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_attained_material_axis_of_a_true_logarithmic_arm_supplies_the_inverse_of_its_own_positive_Gaussian_quadrant_in_the_original_spacetime

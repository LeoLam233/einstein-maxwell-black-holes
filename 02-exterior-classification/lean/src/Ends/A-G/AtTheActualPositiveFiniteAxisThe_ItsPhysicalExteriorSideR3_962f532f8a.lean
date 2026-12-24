import C30RSeatEndsTheTransverseOriginalFiniteCutRecutInTheActualAffineNormalExponentialUsesItsOwnInvariantProductABAsSmoothInwardCoordinateAndPreservesEveryOriginalAngularLabelR3
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge GeodesicPath
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => ((ℝ×Ω)×ℝ)
def actualFiniteProductToNormal (w:Z):E:=materialFiniteNormalPoint w.2 (w.1.1/w.2) w.1.2
def actualFiniteNormalToProduct (v:E):Z:=((v 0*v 1,(v 2,v 3)),v 0)
def actualFiniteNormalToGaussian (κ s:ℝ)(v:E):Z:=((κ*v 0*v 1/2,(v 2,v 3)),Real.log (v 0)/κ+s)
def actualFiniteGaussianToNormal (κ s:ℝ)(w:Z):E:=
  let a:=Real.exp (κ*(w.2-s))
  materialFiniteNormalPoint a (2*w.1.1/(κ*a)) w.1.2
private theorem finNormal_all (v:E):materialFiniteNormalPoint (v 0) (v 1) (v 2,v 3)=v:=by
  ext i;fin_cases i <;> simp [materialFiniteNormalPoint,eAxis]
private theorem prod_inv_left (z:Z)(nz:z.2≠0):actualFiniteNormalToProduct (actualFiniteProductToNormal z)=z:=by
  rcases z with ⟨⟨d,u⟩,a⟩;change a≠0 at nz
  obtain ⟨a',b',u'⟩:=materialFiniteNormalPoint_reads a (d/a) u
  unfold actualFiniteProductToNormal actualFiniteNormalToProduct
  dsimp only [Prod.fst,Prod.snd] at *;rw [a',b',u',show a*(d/a)=d by field_simp]
private theorem prod_inv_right (v:E)(nz:v 0≠0):actualFiniteProductToNormal (actualFiniteNormalToProduct v)=v:=by
  change materialFiniteNormalPoint (v 0) (v 0*v 1/v 0) _=_
  rw [show v 0*v 1/v 0=v 1 by field_simp];exact finNormal_all v
private theorem gauss_inv_left (κ s:ℝ)(kp:0<κ)(w:Z):actualFiniteNormalToGaussian κ s (actualFiniteGaussianToNormal κ s w)=w:=by
  rcases w with ⟨⟨r,u⟩,t⟩
  let a:=Real.exp (κ*(t-s))
  have ap:0<a:=Real.exp_pos _
  obtain ⟨a',b',u'⟩:=materialFiniteNormalPoint_reads a (2*r/(κ*a)) u
  let v:=materialFiniteNormalPoint a (2*r/(κ*a)) u
  change ((κ*(v 0)*(v 1)/2,(v 2,v 3)),Real.log (v 0)/κ+s)=_
  rw [show v 0=a from a',show v 1=2*r/(κ*a) from b',show (v 2,v 3)=u from u']
  have p:κ*a*(2*r/(κ*a))/2=r:=by field_simp [kp.ne',ap.ne'] <;> ring
  have q:Real.log a/κ+s=t:=by dsimp only [a];rw [Real.log_exp];field_simp [kp.ne'] <;> ring
  rw [p,q]
private theorem gauss_inv_right (κ s:ℝ)(kp:0<κ)(v:E)(ap:0<v 0):actualFiniteGaussianToNormal κ s (actualFiniteNormalToGaussian κ s v)=v:=by
  have p:Real.exp (κ*(Real.log (v 0)/κ+s-s))=v 0:=by
    rw [add_sub_cancel_right,show κ*(Real.log (v 0)/κ)=Real.log (v 0) by field_simp [kp.ne'],Real.exp_log ap]
  change materialFiniteNormalPoint (Real.exp (κ*(Real.log (v 0)/κ+s-s))) (2*(κ*v 0*v 1/2)/(κ*Real.exp (κ*(Real.log (v 0)/κ+s-s)))) (v 2,v 3)=v
  rw [p,show 2*(κ*v 0*v 1/2)/(κ*v 0)=v 1 by field_simp [kp.ne',ap.ne'] <;> ring];exact finNormal_all v

/-- A signed local chart in the actual invariant product, not just a
parametrization of points already in an image.  The inverse first reads the
Gaussian event in the very same fixed Fermi chart, then multiplies its two
normal readings. -/
theorem the_change_from_the_actual_invariant_product_at_a_finite_positive_affine_axis_to_its_original_gaussian_clock_and_radius_is_a_two_sided_smooth_germ_preserving_the_exact_positive_half
    (κ s a:ℝ)(u:Ω)(kp:0<κ)(ap:0<a)(e:OpenPartialHomeomorph E E)
    (U:Set E)(uo:IsOpen U)(sub:U⊆e.source)
    (base:materialFiniteNormalPoint a 0 u∈U)(fixed:e (materialFiniteNormalPoint a 0 u)=materialFiniteNormalPoint a 0 u)
    (ef:ContDiffAt ℝ ∞ e (materialFiniteNormalPoint a 0 u))(eb:ContDiffAt ℝ ∞ e.symm (e (materialFiniteNormalPoint a 0 u)))
    (quadrant:∀v∈U,(0<(e v) 0 ∧ 0<(e v) 1)↔(0<v 0 ∧ 0<v 1)):
    let z:Z:=((0,u),a);let p:Z:=((0,u),Real.log a/κ+s)
    let f:=actualFiniteNormalToGaussian κ s ∘ e ∘ actualFiniteProductToNormal
    let b:=actualFiniteNormalToProduct ∘ e.symm ∘ actualFiniteGaussianToNormal κ s
    f z=p ∧ b p=z ∧ ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ b p ∧
      (b∘f)=ᶠ[𝓝 z] id ∧ (f∘b)=ᶠ[𝓝 p] id ∧
      ∀ᶠ w in 𝓝 z,0<(f w).1.1↔0<w.1.1:=by
  intro z p f b
  let v:=materialFiniteNormalPoint a 0 u
  obtain ⟨va,vb,vu⟩:=materialFiniteNormalPoint_reads a 0 u
  have az:actualFiniteProductToNormal z=v:=by simp [actualFiniteProductToNormal,z,v]
  have pz:actualFiniteNormalToGaussian κ s v=p:=by change ((κ*(v 0)*(v 1)/2,(v 2,v 3)),Real.log (v 0)/κ+s)=_;rw [show v 0=a from va,show v 1=0 from vb,show (v 2,v 3)=u from vu];simp [p]
  have ev:e v=v:=fixed
  have efb:e.symm v=v:=by rw [←ev,e.left_inv (sub base),ev]
  have zc:ContDiffAt ℝ ∞ actualFiniteProductToNormal z:=by
    unfold actualFiniteProductToNormal materialFiniteNormalPoint
    change ContDiffAt ℝ ∞ (fun w:Z=>w.2 • eAxis 0+(w.1.1/w.2) • eAxis 1+w.1.2.1 • eAxis 2+w.1.2.2 • eAxis 3) (((0:ℝ),u),a)
    fun_prop (disch:=exact ap.ne')
  have vpc:ContDiff ℝ ∞ actualFiniteNormalToProduct:=by unfold actualFiniteNormalToProduct;fun_prop
  have aread:ContDiffAt ℝ ∞ (fun v:E=>v 0) v:=(axisRead 0).contDiff.contDiffAt
  have pcon:ContDiffAt ℝ ∞ (actualFiniteNormalToGaussian κ s) v:=by
    unfold actualFiniteNormalToGaussian;fun_prop (disch:=exact va.symm ▸ ap.ne')
  have gw:ContDiff ℝ ∞ (actualFiniteGaussianToNormal κ s):=by
    let A:=fun w:Z=>Real.exp (κ*(w.2-s))
    have hs:ContDiff ℝ ∞ A:=by unfold A;fun_prop
    have ds:ContDiff ℝ ∞ (fun w:Z=>2*w.1.1/(κ*A w)):=
      (contDiff_const.mul (contDiff_fst.comp contDiff_fst)).div (contDiff_const.mul hs) (fun z=>mul_ne_zero kp.ne' (Real.exp_ne_zero _))
    have as:ContDiff ℝ ∞ (fun w:Z=>w.1.2.1):=by fun_prop
    have at':ContDiff ℝ ∞ (fun w:Z=>w.1.2.2):=by fun_prop
    exact ((((hs.smul contDiff_const).add (ds.smul contDiff_const)).add (as.smul contDiff_const)).add (at'.smul contDiff_const))
  have vpos:0<v 0:=va.symm ▸ ap
  have bv:actualFiniteGaussianToNormal κ s p=v:=by rw [←pz,gauss_inv_right κ s kp v vpos]
  have vz:actualFiniteNormalToProduct v=z:=by rw [←az,prod_inv_left z ap.ne']
  have ez:e (actualFiniteProductToNormal z)=v:=by rw [az,ev]
  have es:e.symm (actualFiniteGaussianToNormal κ s p)=v:=by rw [bv,efb]
  have fe:f z=p:=by change actualFiniteNormalToGaussian κ s (e (actualFiniteProductToNormal z))=p;rw [ez,pz]
  have be:b p=z:=by change actualFiniteNormalToProduct (e.symm (actualFiniteGaussianToNormal κ s p))=z;rw [es,vz]
  have ce:ContDiffAt ℝ ∞ (e∘actualFiniteProductToNormal) z:=(az.symm ▸ (show ContDiffAt ℝ ∞ e v from ef)).comp z zc
  have ee:ContDiffAt ℝ ∞ e.symm v:=ev ▸ eb
  have cb:ContDiffAt ℝ ∞ (e.symm∘actualFiniteGaussianToNormal κ s) p:=(bv.symm ▸ ee).comp p gw.contDiffAt
  have fs:ContDiffAt ℝ ∞ f z:=(ez.symm ▸ pcon).comp z ce
  have bs:ContDiffAt ℝ ∞ b p:=vpc.contDiffAt.comp p cb
  refine ⟨fe,be,fs,bs,?_,?_,?_⟩
  · have nU:∀ᶠ w in 𝓝 z,actualFiniteProductToNormal w∈U:=zc.continuousAt.eventually (uo.mem_nhds (az.symm ▸ base))
    have nA:∀ᶠ w in 𝓝 z,0<(e (actualFiniteProductToNormal w)) 0:=
      ((show ContinuousAt (fun v:E=>v 0) (e (actualFiniteProductToNormal z)) from ez.symm ▸ aread.continuousAt).comp (f:=e∘actualFiniteProductToNormal) ce.continuousAt).eventually (lt_mem_nhds (by change 0<(e (actualFiniteProductToNormal z)) 0;rw [ez];exact vpos))
    filter_upwards [nU,nA,(show ∀ᶠ w:Z in 𝓝 z,0<w.2 from continuousAt_snd.eventually (lt_mem_nhds ap))] with w hw wa wt
    change actualFiniteNormalToProduct (e.symm (actualFiniteGaussianToNormal κ s (actualFiniteNormalToGaussian κ s (e (actualFiniteProductToNormal w)))))=w
    rw [gauss_inv_right κ s kp _ wa,e.left_inv (sub hw),prod_inv_left w wt.ne']
  · have tv:v∈e.target:=ev ▸ e.map_source (sub base)
    have nT:∀ᶠ w in 𝓝 p,actualFiniteGaussianToNormal κ s w∈e.target:=gw.continuous.continuousAt.eventually (e.open_target.mem_nhds (bv.symm ▸ tv))
    have nA:∀ᶠ w in 𝓝 p,0<(e.symm (actualFiniteGaussianToNormal κ s w)) 0:=
      ((show ContinuousAt (fun v:E=>v 0) (e.symm (actualFiniteGaussianToNormal κ s p)) from es.symm ▸ aread.continuousAt).comp (f:=e.symm∘actualFiniteGaussianToNormal κ s) cb.continuousAt).eventually (lt_mem_nhds (by change 0<(e.symm (actualFiniteGaussianToNormal κ s p)) 0;rw [es];exact vpos))
    filter_upwards [nT,nA] with w hw wa
    change actualFiniteNormalToGaussian κ s (e (actualFiniteProductToNormal (actualFiniteNormalToProduct (e.symm (actualFiniteGaussianToNormal κ s w)))))=w
    rw [prod_inv_right _ wa.ne',e.right_inv hw,gauss_inv_left κ s kp]
  · have nU:∀ᶠ w in 𝓝 z,actualFiniteProductToNormal w∈U:=zc.continuousAt.eventually (uo.mem_nhds (az.symm ▸ base))
    have nA:∀ᶠ w in 𝓝 z,0<(e (actualFiniteProductToNormal w)) 0:=
      ((show ContinuousAt (fun v:E=>v 0) (e (actualFiniteProductToNormal z)) from ez.symm ▸ aread.continuousAt).comp (f:=e∘actualFiniteProductToNormal) ce.continuousAt).eventually (lt_mem_nhds (by change 0<(e (actualFiniteProductToNormal z)) 0;rw [ez];exact vpos))
    filter_upwards [nU,nA,(show ∀ᶠ w:Z in 𝓝 z,0<w.2 from continuousAt_snd.eventually (lt_mem_nhds ap))] with w hw wa wt
    let h:=actualFiniteProductToNormal w
    obtain ⟨a',b',_⟩:=materialFiniteNormalPoint_reads w.2 (w.1.1/w.2) w.1.2
    have qr:0<(e h) 1↔0<h 1:=by
      constructor
      · exact fun k=>((quadrant h hw).mp ⟨wa,k⟩).2
      · exact fun k=>((quadrant h hw).mpr ⟨(show h 0=w.2 from a').symm ▸ wt,k⟩).2
    change 0<κ*(e h) 0*(e h) 1/2 ↔ 0<w.1.1
    rw [div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2),mul_pos_iff_of_pos_left (mul_pos kp wa),qr,show h 1=w.1.1/w.2 from b',div_pos_iff_of_pos_right wt]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_change_from_the_actual_invariant_product_at_a_finite_positive_affine_axis_to_its_original_gaussian_clock_and_radius_is_a_two_sided_smooth_germ_preserving_the_exact_positive_half

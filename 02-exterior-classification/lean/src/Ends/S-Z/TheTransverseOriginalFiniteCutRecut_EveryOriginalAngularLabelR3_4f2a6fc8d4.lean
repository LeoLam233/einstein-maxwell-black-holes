import C30RSeatEndsTheActualFiniteGaussianAxisOfANamedMissingSideHasTheUniqueSmoothHeightOfTheOriginalSpacelikeSectionInItsOwnSignedPhysicalRoomR3
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge GeodesicPath ClassificationInput
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
def materialFiniteNormalPoint (a b:ℝ)(y:Ω):E:=a • eAxis 0+b • eAxis 1+y.1 • eAxis 2+y.2 • eAxis 3
theorem materialFiniteNormalPoint_reads (a b:ℝ)(y:Ω):
    let z:=materialFiniteNormalPoint a b y
    z 0=a ∧ z 1=b ∧ (z 2,z 3)=y:=by
  intro z;simp [z,materialFiniteNormalPoint,eAxis]
/-- At a finite positive affine axis the old clock derivative in the
true normal-exponential coordinates is `1/(κ A)`.  In particular the
new radial variable is the *same normal product* at every angle.  The
signed implicit equation is imposed on the actual old cut and no finite
limit is asserted of the half-logarithm of the ratio of the normal legs. -/
theorem the_finite_old_clock_root_written_in_its_same_axis_fixing_normal_exponential_has_a_unique_smooth_actual_axis_height_over_the_true_product_of_the_two_normal_legs_and_the_original_screen
    {M:Type*}(D:Set M)(S:Set D)(J:ℝ→ℝ×Ω→M)(κ s a:ℝ)(kp:0<κ)(ap:0<a)(u:Ω)
    (e:E→E)(es:ContDiffAt ℝ ∞ e (materialFiniteNormalPoint a 0 u))
    (fixed:∀ᶠ t in 𝓝 a,e (materialFiniteNormalPoint t 0 u)=materialFiniteNormalPoint t 0 u)
    (g:ℝ×Ω→ℝ)(gs:ContDiffAt ℝ ∞ g (0,u))(g0:g (0,u)=Real.log a/κ+s)
    (old:∀ᶠ w:(ℝ×Ω)×ℝ in 𝓝 (((0:ℝ),u),Real.log a/κ+s),∀q:D,
      q.val=J w.1.1 (w.2,w.1.2)→(q∈S↔w.2=g w.1)):
    let X:=ℝ×Ω;let x:X:=(0,u)
    let pack:=fun z:X×ℝ=>materialFiniteNormalPoint z.2 (z.1.1/z.2) z.1.2
    let rd:=fun z:X×ℝ=>e (pack z)
    let native:=fun z:X×ℝ=>J (κ*(rd z) 0*(rd z) 1/2) (Real.log ((rd z) 0)/κ+s,((rd z) 2,(rd z) 3))
    ∃b:X→ℝ,b x=a ∧ ContDiffAt ℝ ∞ b x ∧ (∀ᶠ z in 𝓝 x,0<b z) ∧
      ∀ᶠ z:X×ℝ in 𝓝 (x,a),∀q:D,q.val=native z→(q∈S↔z.2=b z.1):=by
  intro X x pack rd native
  let w: X×ℝ:=(x,a)
  have pk:pack w=materialFiniteNormalPoint a 0 u:=by simp [pack,w,x]
  have rs:ContDiffAt ℝ ∞ rd w:=by
    have outer:ContDiffAt ℝ ∞ e (pack w):=pk.symm ▸ es
    apply outer.comp w
    change ContDiffAt ℝ ∞ (fun z:(ℝ×Ω)×ℝ=>z.2 • eAxis 0+(z.1.1/z.2) • eAxis 1+z.1.2.1 • eAxis 2+z.1.2.2 • eAxis 3) (((0:ℝ),u),a)
    fun_prop (disch:=exact ap.ne')
  let row:=fun (i:Ix4)(z:X×ℝ)=>axisRead i (rd z)
  have val(i:Ix4):ContDiffAt ℝ ∞ (row i) w:=(axisRead i).contDiff.contDiffAt.comp w rs
  have fixw:e (materialFiniteNormalPoint a 0 u)=materialFiniteNormalPoint a 0 u:=fixed.self_of_nhds
  have r0:rd w=materialFiniteNormalPoint a 0 u:=by change e (pack w)=_;rw [pk,fixw]
  have out:row 0 w=a ∧ row 1 w=0 ∧ (row 2 w,row 3 w)=u:=by
    change (rd w) 0=a ∧ (rd w) 1=0 ∧ ((rd w) 2,(rd w) 3)=u
    rw [r0];exact materialFiniteNormalPoint_reads a 0 u
  let res:=fun z:X×ℝ=>(κ*row 0 z*row 1 z/2,(row 2 z,row 3 z))
  let tim:=fun z:X×ℝ=>Real.log (row 0 z)/κ+s
  have rz:res w=((0:ℝ),u):=by change (κ*row 0 w*row 1 w/2,(row 2 w,row 3 w))=_;rw [out.2.1,out.2.2];simp
  have tz:tim w=Real.log a/κ+s:=by change Real.log (row 0 w)/κ+s=_;rw [out.1]
  have cs:ContDiffAt ℝ ∞ res w:=(((contDiffAt_const.mul (val 0)).mul (val 1)).div_const _).prodMk ((val 2).prodMk (val 3))
  have ts:ContDiffAt ℝ ∞ tim w:=((((val 0).log (out.1 ▸ ap.ne')).div_const κ).add contDiffAt_const)
  let Φ:=fun z:X×ℝ=>tim z-g (res z)
  have fs:ContDiffAt ℝ ∞ Φ w:=ts.sub ((show ContDiffAt ℝ ∞ g (res w) from rz.symm ▸ gs).comp w cs)
  have zero:Φ w=0:=by change tim w-g (res w)=0;rw [tz,rz,g0,sub_self]
  let l:=fun t:ℝ=>(x,t)
  have axis:(Φ ∘ l)=ᶠ[𝓝 a](fun t:ℝ=>Real.log t/κ+s-g (0,u)):=by
    filter_upwards [fixed] with t fix
    have n:pack (l t)=materialFiniteNormalPoint t 0 u:=by simp [pack,l,x]
    have z:rd (l t)=materialFiniteNormalPoint t 0 u:=by change e (pack (l t))=_;rw [n,fix]
    obtain ⟨a',b',u'⟩:=materialFiniteNormalPoint_reads t 0 u
    change Real.log ((rd (l t)) 0)/κ+s-g (κ*(rd (l t)) 0*(rd (l t)) 1/2,((rd (l t)) 2,(rd (l t)) 3))=_
    rw [z,a',b',u'];simp
  have ld:HasDerivAt l ((0:X),1) a:=(hasDerivAt_const a x).prodMk (hasDerivAt_id' a)
  have col:HasDerivAt (Φ ∘ l) (fderiv ℝ Φ w (0,1)) a:=fs.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt a ld
  have alt:HasDerivAt (Φ ∘ l) (a⁻¹/κ) a:=
    ((((Real.hasDerivAt_log ap.ne').div_const κ).add_const s).sub_const (g (0,u))).congr_of_eventuallyEq axis
  have non:fderiv ℝ Φ w (0,1)≠0:=by rw [col.unique alt];exact div_ne_zero (inv_ne_zero ap.ne') kp.ne'
  obtain ⟨b,bx,bs,gr⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates {z|Φ z=0} x a Φ fs zero non (Eventually.of_forall (fun _=>Iff.rfl))
  have bp:∀ᶠ z in 𝓝 x,0<b z:=bs.continuousAt.eventually (lt_mem_nhds (bx.symm ▸ ap))
  refine ⟨b,bx,bs,bp,?_⟩
  let wr:=fun z:X×ℝ=>(res z,tim z)
  have ww:wr w=(((0:ℝ),u),Real.log a/κ+s):=Prod.ext rz tz
  have c:Tendsto wr (𝓝 w) (𝓝 (((0:ℝ),u),Real.log a/κ+s)):=ww ▸ (cs.continuousAt.prodMk ts.continuousAt).tendsto
  filter_upwards [gr,c.eventually old] with z g' read
  intro q qw
  have eq:q∈S↔tim z=g (res z):=read q qw
  exact eq.trans ((sub_eq_zero.symm : tim z=g (res z)↔Φ z=0).trans g')
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_finite_old_clock_root_written_in_its_same_axis_fixing_normal_exponential_has_a_unique_smooth_actual_axis_height_over_the_true_product_of_the_two_normal_legs_and_the_original_screen

import C30RTod5EachTrueSaturatedPhysicalEndEntersTheActualGlobalMatchingBookFromItsOwnLocalClockGerms

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)} {θ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- Rescaling a true log-depth changes only its physical radial
covector. For the ordinary Rindler convention a=1/2, while the
complete future stationary time and its absolute temporal cone
are the already proved ones. -/
def c30rTod5_the_actual_affine_change_of_end_depth_keeps_the_identical_physical_clock_and_its_uniform_temporal_cone
    (D:RestActualOriginalPhysicalEndReceipt H θ){U V:Set Q}{d e:Q→ℝ}
    (C:C30RTod5ActualDeepEndClock D U d)(inc:V⊆U)(a b:ℝ)(ap:0<a)
    (read:∀q∈V,e q=a*d q+b):
    C30RTod5ActualDeepEndClock D V e := by
  let L:c30rTod5ActualPhysicalSaturation D V⊆c30rTod5ActualPhysicalSaturation D U:=
    fun _ h=>by obtain ⟨p,hp,rfl⟩:=h;exact ⟨p,inc hp,rfl⟩
  let ℓ:=fun p:M=>a*C.ell p+b
  have ls:ContMDiffOn STModel RModel ∞ ℓ (c30rTod5ActualPhysicalSaturation D V):=
    ((contMDiffOn_const : ContMDiffOn STModel RModel ∞ (fun _:M=>a) _).mul (C.ellS.mono L)).add contMDiffOn_const
  refine {
    t:=C.t,ell:=ℓ,tS:=C.tS.mono L,ellS:=ls
    readEll:=fun p h=>by change a*C.ell p.val+b=e _;rw [C.readEll p (inc h),read _ h]
    affine:=fun p h=>C.affine p (inc h)
    future:=fun p h=>C.future p (L h)
    c:=C.c,k:=a*C.k,cp:=C.cp,kp:=mul_pos ap C.kp
    frame:=?_ }
  intro p hp
  obtain ⟨Y,cone,ratio⟩:=C.frame p (L hp)
  let T:=fderiv ℝ (actualGraphWriteOwnEndClock p Y C.t) 0
  let R:=fderiv ℝ (actualGraphWriteOwnEndClock p Y C.ell) 0
  have f:actualGraphWriteOwnEndClock p Y ℓ=(fun x=>a*actualGraphWriteOwnEndClock p Y C.ell x+b):=rfl
  have df:fderiv ℝ (actualGraphWriteOwnEndClock p Y ℓ) 0=a • R:=by
    rw [f,fderiv_add_const]
    exact congrFun (fderiv_const_smul_field (𝕜:=ℝ) (f:=actualGraphWriteOwnEndClock p Y C.ell) a) 0
  refine ⟨Y,cone,?_⟩
  change ‖fderiv ℝ (actualGraphWriteOwnEndClock p Y ℓ) 0‖≤(a*C.k)*‖T‖
  rw [df,norm_smul,Real.norm_eq_abs,abs_of_pos ap,mul_assoc]
  exact mul_le_mul_of_nonneg_left ratio ap.le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_affine_change_of_end_depth_keeps_the_identical_physical_clock_and_its_uniform_temporal_cone

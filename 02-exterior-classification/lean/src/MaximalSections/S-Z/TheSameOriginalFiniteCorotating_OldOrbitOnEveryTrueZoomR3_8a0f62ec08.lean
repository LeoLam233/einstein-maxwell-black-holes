import C30RTod5EverySelectedPositiveFiniteCapRegraphsTheSameActualOldSectionInItsOwnFixedCorotatingAngleAtAllTimesR4
import C30RTod5TheMeasuredInteriorAngleOfTheSameActualFiniteGraphSuppliesItsBoundedJetAndStrictPressureInTheTrueRegularSignedRoom

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

def c30rTod5FiniteZoomMaterialRadius (r:ℝ)(z:E):ℝ:=r*axisRead 1 z

def c30rTod5FiniteZoomMaterialAngle (y:Ω)(r:ℝ)(z:E):Ω:=
  y+r • (axisRead 2 z,axisRead 3 z)

def c30rTod5FiniteZoomSpaceRadius (r:ℝ)(x:V):ℝ:=r*x 0

def c30rTod5FiniteZoomSpaceAngle (y:Ω)(r:ℝ)(x:V):Ω:=
  y+r • (x 1,x 2)

theorem c30rTod5_the_actual_material_radius_and_angle_of_a_finite_zoom_do_not_depend_on_its_tilted_height
    (h:V→ℝ)(x:V)(r:ℝ)(y:Ω):
    let j:=actualGraphTiltedRepackImmersion h
    axisRead 0 (j x)=h x ∧
    c30rTod5FiniteZoomMaterialRadius r (j x)=c30rTod5FiniteZoomSpaceRadius r x ∧
    c30rTod5FiniteZoomMaterialAngle y r (j x)=c30rTod5FiniteZoomSpaceAngle y r x:=by
  intro j
  obtain ⟨t,s⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (h x,x)
  refine ⟨t,?_⟩
  have X : axisRead 1 (j x)=x 0:=s 0
  have Y : axisRead 2 (j x)=x 1:=s 1
  have Z : axisRead 3 (j x)=x 2:=s 2
  unfold c30rTod5FiniteZoomMaterialRadius c30rTod5FiniteZoomSpaceRadius
    c30rTod5FiniteZoomMaterialAngle c30rTod5FiniteZoomSpaceAngle
  rw [X,Y,Z]
  exact ⟨rfl,rfl⟩

/-- Use the very same corotating section on the actual physical ratio
box. Its time orientation may be reversed, but the displayed point on
the old surface, the reference radius and the material angle do not
change. -/
theorem c30rTod5_the_same_positive_corotating_native_section_supplies_the_true_smooth_bounded_height_for_every_actual_finite_zoom
    {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C][ChartedSpace Ω C]
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:OpenPartialHomeomorph C Ω)(u:Q→ℝ)
    (P:ℝ→C→C)(h:ℝ×C→ℝ)(l B r σ:ℝ)(y:Ω)(rp:0<r)(ss:σ^2=1)
    (as:ContMDiffOn I₂ I₂ ∞ a.symm a.target):
    let O:Set (ℝ×C):=Ioi l×ˢuniv
    let R:=fun z:ℝ×C=>(z.1,P (-h z) z.2)
    ContMDiffOn PC RModel ∞ h O→(∀z∈O,|h z|≤B) →
    EqOn (u∘e.symm∘R) h O→
    let rad:=c30rTod5FiniteZoomSpaceRadius r
    let ang:=c30rTod5FiniteZoomSpaceAngle y r
    let V₀:={x:V|0<x 0 ∧ l< -Real.log (rad x) ∧ ang x∈a.target}
    let recv:=fun x:V=>(-Real.log (rad x),a.symm (ang x))
    let v:=fun x:V=>σ*h (recv x)
    let j:=actualGraphTiltedRepackImmersion v
    IsOpen V₀ ∧ ContDiffOn ℝ ∞ v V₀ ∧ (∀x∈V₀,|v x|≤B) ∧
      ∀x∈V₀,let w:=j x
        let q:=e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius r w),
          P (-(σ*axisRead 0 w)) (a.symm (c30rTod5FiniteZoomMaterialAngle y r w)))
        σ*axisRead 0 w=u q:=by
  intro O R hs bound read rad ang V₀ recv v j
  let W:Set V:={x:V|0<x 0}
  let d:=fun x:V=> -Real.log (rad x)
  let ax(i:Ix3):V→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have wO:IsOpen W:=isOpen_lt (continuous_const (y:=(0:ℝ))) (ax 0).continuous
  have radc:ContDiff ℝ ∞ rad:=contDiff_const.mul (ax 0).contDiff
  have dp(x:V)(X:x∈W):0<rad x:=mul_pos rp X
  have ds:ContDiffOn ℝ ∞ d W:=(radc.contDiffOn.log (fun x X=>(dp x X).ne')).neg
  have angc:ContDiff ℝ ∞ ang:=contDiff_const.add (((ax 1).prod (ax 2)).contDiff.const_smul r)
  have Vopen:IsOpen V₀:=by
    have D:V₀=(W∩d ⁻¹' Ioi l) ∩ ang ⁻¹' a.target:=by ext x;simp only [V₀,W,d,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Ioi];tauto
    rw [D]
    exact (ds.continuousOn.isOpen_inter_preimage wO isOpen_Ioi).inter
      (a.open_target.preimage angc.continuous)
  have inside(x:V)(X:x∈V₀):recv x∈O:=⟨X.2.1,mem_univ _⟩
  have rs:ContMDiffOn NativeSpaceModel PC ∞ recv V₀:=
    (contMDiffOn_iff_contDiffOn.mpr (ds.mono (fun _ X=>X.1))).prodMk
      (as.comp (contMDiffOn_iff_contDiffOn.mpr angc.contDiffOn) (fun _ X=>X.2.2))
  have vs:ContDiffOn ℝ ∞ v V₀:=contDiffOn_const.mul
    (contMDiffOn_iff_contDiffOn.mp (hs.comp rs inside))
  have one:|σ|=1:=by
    have e:|σ|^2=1^2:=by rw [sq_abs,ss,one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp e
  refine ⟨Vopen,vs,fun x X=>?_,?_⟩
  · change |σ*h (recv x)|≤B
    rw [abs_mul,one,one_mul];exact bound _ (inside x X)
  · intro x X w q
    obtain ⟨t,rEq,aEq⟩:=c30rTod5_the_actual_material_radius_and_angle_of_a_finite_zoom_do_not_depend_on_its_tilted_height v x r y
    have scale:σ*v x=h (recv x):=by
      change σ*(σ*h (recv x))=_
      rw [←mul_assoc,←pow_two,ss,one_mul]
    change σ*axisRead 0 (j x)=u (e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius r (j x)),
      P (-(σ*axisRead 0 (j x))) (a.symm (c30rTod5FiniteZoomMaterialAngle y r (j x)))))
    rw [t,scale,rEq,aEq]
    exact (read (inside x X)).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_corotating_native_section_supplies_the_true_smooth_bounded_height_for_every_actual_finite_zoom

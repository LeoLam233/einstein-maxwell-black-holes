import C30RTod5ThePositivePhysicalDoubleNormalPairHasItsExactSmoothClockAndRadiusAsOneOriginalPolarCoordinateRoomR3
import C30RTod5TheOriginalCompactAngularBodyChoosesOneDepthAndOneSetOfNativeMetricPricesWithoutChangingAnyChartR5
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "R₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "P₄" => (ModelWithCorners.prod R₁ (ModelWithCorners.prod R₁ R₂))
local notation "N₄" => (ModelWithCorners.prod R₂ R₂)

variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
variable {F G M:Type*}[NormedAddCommGroup F][NormedSpace ℝ F][TopologicalSpace G]
  [TopologicalSpace M][ChartedSpace G M]

def c30rTod5ActualPositivePolarWithTheSameAngle (κ:ℝ)(kp:0<κ):
    OpenPartialHomeomorph (ℝ×(ℝ×C)) ((ℝ×ℝ)×C):=
  (Homeomorph.prodAssoc ℝ ℝ C).symm.toOpenPartialHomeomorph.trans
    ((c30rTod5ActualPositiveNormalPolarRoom κ kp).prod (OpenPartialHomeomorph.refl C))

theorem c30rTod5_smooth_positive_normal_reparameterization_leaves_the_actual_angular_mark_unchanged
    (κ:ℝ)(kp:0<κ):
    let W:=c30rTod5ActualPositivePolarWithTheSameAngle (C:=C) κ kp
    ContMDiff P₄ N₄ ∞ W ∧ ∀ z∈W.target,ContMDiffAt N₄ P₄ ∞ W.symm z := by
  intro W
  let A:=c30rTod5ActualPositiveNormalPolarRoom κ kp
  have pris:=c30rTod5_the_original_positive_lorentz_normal_polar_room_and_its_logarithmic_inverse_are_smooth_in_the_same_two_real_physical_columns κ kp
  have rd:ContMDiff P₄ R₁ ∞ (fun x:ℝ×(ℝ×C)=>x.1):=contMDiff_fst
  have td:ContMDiff P₄ R₁ ∞ (fun x:ℝ×(ℝ×C)=>x.2.1):=
    contMDiff_fst.comp contMDiff_snd
  have yd:ContMDiff P₄ R₂ ∞ (fun x:ℝ×(ℝ×C)=>x.2.2):=
    contMDiff_snd.comp contMDiff_snd
  have ang:ContMDiff P₄ R₂ ∞ (fun x:ℝ×(ℝ×C)=>(x.1,x.2.1)):=by
    exact rd.prodMk_space td
  have as:ContMDiff R₂ R₂ ∞ A:=contMDiff_iff_contDiff.mpr pris.1
  refine ⟨(as.comp ang).prodMk yd,?_⟩
  intro z hz
  have ht:z.1∈A.target:=hz.1.1
  have av:ContDiffAt ℝ ∞ A.symm z.1:=
    pris.2.contDiffAt (A.open_target.mem_nhds ht)
  have n:ContMDiffAt N₄ R₂ ∞ (fun z: (ℝ×ℝ)×C=>A.symm z.1) z:=
    (contMDiffAt_iff_contDiffAt.mpr av).comp z contMDiffAt_fst
  have f:ContMDiff R₂ R₁ ∞ (Prod.fst:ℝ×ℝ→ℝ):=contMDiff_iff_contDiff.mpr contDiff_fst
  have t:ContMDiff R₂ R₁ ∞ (Prod.snd:ℝ×ℝ→ℝ):=contMDiff_iff_contDiff.mpr contDiff_snd
  exact ((f _).comp z n).prodMk (((t _).comp z n).prodMk contMDiffAt_snd)

/-- In the whole stripe of sufficiently small positive physical radii
the two-normal exponentiation is read by an actual invertible
spacetime chart, with no assertion that an unattained point is itself
in spacetime. At the balanced reference the radius/time switch is
exact, including the original angular label. -/
theorem c30rTod5_one_actual_compact_angular_body_has_true_smooth_polar_spacetime_rooms_at_every_small_balanced_reference
    (I:ModelWithCorners ℝ F G)[CompactSpace C]
    (κ:ℝ)(kp:0<κ)(Y:((ℝ×ℝ)×C)→M)
    (near:∀y:C,∀ᶠ z:(ℝ×ℝ)×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→
      ∃E:OpenPartialHomeomorph ((ℝ×ℝ)×C) M,
        z∈E.source∧Y=ᶠ[𝓝 z]E∧ContMDiffAt N₄ I ∞ Y z∧ContMDiffAt I N₄ ∞ E.symm (Y z)):
    let H:=c30rTod5ActualPositivePolarWithTheSameAngle (C:=C) κ kp
    let J:=Y∘H
    ∃δ>0,∀ r∈Ioo (0:ℝ) δ,∀y:C,
      ∃ U:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
        (r,0,y)∈U.source ∧ EqOn J U U.source ∧
        ContMDiffAt P₄ I ∞ J (r,0,y) ∧ ContMDiffAt I P₄ ∞ U.symm (J (r,0,y)):=by
  classical
  intro H J
  let Good(z:(ℝ×ℝ)×C):Prop:=
    ∃E:OpenPartialHomeomorph ((ℝ×ℝ)×C) M,
      z∈E.source∧Y=ᶠ[𝓝 z]E∧ContMDiffAt N₄ I ∞ Y z∧ContMDiffAt I N₄ ∞ E.symm (Y z)
  let Price (a _b _K:ℝ)(y:C):Prop:=∀r∈Ioo (0:ℝ) a,Good ((r,r),y)
  have mono {a b K a' b' K':ℝ}(aa:a'≤a)(_bb:b'≤b)(_KK:K≤K')(y:C)(h:Price a b K y):Price a' b' K' y:=
    fun r hr=>h r ⟨hr.1,hr.2.trans_le aa⟩
  have loc(y:C):∃a b K:ℝ,0<a∧0<b∧0≤K∧∃U:Set C,IsOpen U∧y∈U∧∀z∈U,Price a b K z:=by
    let diag:ℝ×C→(ℝ×ℝ)×C:=fun q=>((q.1,q.1),q.2)
    have dg:Continuous diag:=(continuous_fst.prodMk continuous_fst).prodMk continuous_snd
    have eh:∀ᶠ q:ℝ×C in 𝓝 (0,y),0<q.1→Good (diag q):=by
      filter_upwards [(dg.tendsto (0,y)).eventually (near y)] with q h
      exact fun qp=>h qp qp
    rw [Filter.Eventually,nhds_prod_eq] at eh
    obtain ⟨S,hs,V,hv,sub⟩:=Filter.mem_prod_iff.mp eh
    obtain ⟨a,ap,as⟩:=Metric.mem_nhds_iff.mp hs
    obtain ⟨U,uv,uo,yu⟩:=mem_nhds_iff.mp hv
    refine ⟨a,1,0,ap,zero_lt_one,le_rfl,U,uo,yu,?_⟩
    intro z zu r hr
    have hx:r∈Metric.ball (0:ℝ) a:=by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1]
      exact hr.2
    have h:(r,z) ∈ S×ˢV:=⟨as hx,uv zu⟩
    exact sub h hr.1
  obtain ⟨δ,_,_,dp,_,_,price⟩:=
    c30rTod5_a_single_late_physical_radius_and_spatial_lower_bound_fit_every_true_angular_chart Price (@mono) loc
  refine ⟨δ,dp,?_⟩
  intro r rr y
  let z:ℝ×(ℝ×C):=(r,0,y)
  have hz:z∈H.source:=⟨mem_univ _,⟨rr.1,mem_univ _⟩,mem_univ _⟩
  have atZ:H z=((r,r),y):=by
    change ((r*Real.exp (κ*0),r*Real.exp (-(κ*0))),y)=_
    simp
  obtain ⟨E,he,nearEq,sm,inv⟩:=show Good (H z) from atZ.symm ▸ (price y r rr)
  have ev:J=ᶠ[𝓝 z](H.trans E):=(H.continuousAt hz).tendsto.eventually nearEq
  obtain ⟨O,hO,oo,zo⟩:=mem_nhds_iff.mp ev
  let U:=(H.trans E).restrOpen O oo
  have q:z∈U.source:=⟨⟨hz,he⟩,zo⟩
  have rs:EqOn J U U.source:=fun v hv=>hO hv.2
  obtain ⟨fw,bw⟩:=c30rTod5_smooth_positive_normal_reparameterization_leaves_the_actual_angular_mark_unchanged (C:=C) κ kp
  have ee:E.symm (Y (H z))=H z:=by rw [nearEq.self_of_nhds,E.left_inv he]
  have bs:ContMDiffAt N₄ P₄ ∞ H.symm (E.symm (J z)):=ee.symm ▸ bw _ (H.map_source hz)
  exact ⟨U,q,rs,sm.comp z (fw z),bs.comp (J z) inv⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_smooth_positive_normal_reparameterization_leaves_the_actual_angular_mark_unchanged
#print axioms EMClassification.Tod4.c30rTod5_one_actual_compact_angular_body_has_true_smooth_polar_spacetime_rooms_at_every_small_balanced_reference

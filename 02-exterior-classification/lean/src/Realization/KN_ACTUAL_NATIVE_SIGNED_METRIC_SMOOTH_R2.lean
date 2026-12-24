
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_AND_FARADAY
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Smoothness of the genuine signed collar metric, including the poles,
from the same five actual scalar observations in an arbitrary ambient
chart. Across the actual collar only Σ is in a denominator. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_native_signed_metric_rational_rows_contDiffAt
    (P:Parameters) (ε:ℝ) (z:SpaceTimeModel)
    (r:SpaceTimeModel→ℝ) (n:Fin 3→SpaceTimeModel→ℝ)
    (t₁ t₂ r₁ r₂:SpaceTimeModel→ℝ) (u v:Fin 3→SpaceTimeModel→ℝ)
    (R:ContDiffAt ℝ ∞ r z) (N:∀i,ContDiffAt ℝ ∞ (n i) z)
    (T₁:ContDiffAt ℝ ∞ t₁ z) (T₂:ContDiffAt ℝ ∞ t₂ z)
    (R₁:ContDiffAt ℝ ∞ r₁ z) (R₂:ContDiffAt ℝ ∞ r₂ z)
    (U:∀i,ContDiffAt ℝ ∞ (u i) z) (V:∀i,ContDiffAt ℝ ∞ (v i) z) (r0:0<r z) :
    ContDiffAt ℝ ∞ (fun x=>wholeSphereKNSignedCollarMetric (radialA P (r x)) P.spin
        (radialDelta P (r x)) ε (fun i=>n i x) ((t₁ x,r₁ x),fun i=>u i x) ((t₂ x,r₂ x),fun i=>v i x)) z := by

  have S : 0<wholeSphereSigma (radialA P (r z)) P.spin (fun i=>n i z) := by
    have eq : wholeSphereSigma (radialA P (r z)) P.spin (fun i=>n i z)=(r z)^2+P.spin^2*(n 2 z)^2 := by
      unfold wholeSphereSigma radialA
      ring
    rw [eq]
    positivity
  have A : ContDiffAt ℝ ∞ (fun x=>radialA P (r x)) z := by
    unfold radialA
    exact (R.pow 2).add contDiffAt_const
  have Δ : ContDiffAt ℝ ∞ (fun x=>radialDelta P (r x)) z := by
    unfold radialDelta
    fun_prop
  have sigD : ContDiffAt ℝ ∞ (fun x=>wholeSphereSigma (radialA P (r x)) P.spin (fun i=>n i x)) z := by
    unfold wholeSphereSigma
    exact A.sub (contDiffAt_const.mul (contDiffAt_const.sub ((N 2).pow 2)))
  let β:=fun x=>wholeSphereSigma (radialA P (r x)) P.spin (fun i=>n i x)
  let a:=fun x=>radialA P (r x)
  let d:=fun x=>radialDelta P (r x)
  let az₁:=fun x=>n 0 x*u 1 x-n 1 x*u 0 x
  let az₂:=fun x=>n 0 x*v 1 x-n 1 x*v 0 x
  let E₁:=fun x=>t₁ x-P.spin*az₁ x
  let E₂:=fun x=>t₂ x-P.spin*az₂ x
  have azA : ContDiffAt ℝ ∞ az₁ z := ((N 0).mul (U 1)).sub ((N 1).mul (U 0))
  have azB : ContDiffAt ℝ ∞ az₂ z := ((N 0).mul (V 1)).sub ((N 1).mul (V 0))
  have EA : ContDiffAt ℝ ∞ E₁ z := T₁.sub (contDiffAt_const.mul azA)
  have EB : ContDiffAt ℝ ∞ E₂ z := T₂.sub (contDiffAt_const.mul azB)
  have core := (((Δ.neg.div sigD S.ne').mul EA).mul EB).add
    ((show ContDiffAt ℝ ∞ (fun _:SpaceTimeModel=>ε) z from contDiffAt_const).mul
      ((EA.mul R₂).add (EB.mul R₁)))
  have screen := sigD.mul ((((U 0).mul (V 0)).add ((U 1).mul (V 1))).add ((U 2).mul (V 2)))
  have K (c:ℝ) : ContDiffAt ℝ ∞ (fun _:SpaceTimeModel=>c) z := contDiffAt_const
  have ax := ((((K (P.spin^2)).mul (A.add sigD)).div sigD S.ne').mul azA).mul azB
  have mix := (((K P.spin).mul A).div sigD S.ne').mul ((T₁.mul azB).add (T₂.mul azA))
  have tail := ((((K (P.spin^2)).mul ((K 1).sub ((N 2).pow 2))).div sigD S.ne').mul T₁).mul T₂
  change ContDiffAt ℝ ∞ (fun x=>
    (-d x)/(β x)*E₁ x*E₂ x+ε*(E₁ x*r₂ x+E₂ x*r₁ x)+
    (β x*(u 0 x*v 0 x+u 1 x*v 1 x+u 2 x*v 2 x)+P.spin^2*(a x+β x)/β x*az₁ x*az₂ x-
      P.spin*a x/β x*(t₁ x*az₂ x+t₂ x*az₁ x)+P.spin^2*(1-(n 2 x)^2)/β x*t₁ x*t₂ x)) z
  exact core.add (((screen.add ax).sub mix).add tail)

theorem kn_actual_native_signed_metric_is_smooth_in_every_ambient_chart
    (P:Parameters) (M:Opens ℝ) (ε:ℝ) [ChartedSpace SpaceTimeModel (KNTrueOpenProduct M)]
    [IsManifold STModel ∞ (KNTrueOpenProduct M)]
    (C:∀i:Fin 5,ContMDiff STModel RModel ∞ (knGenuineProductObservations M i))
    (R:∀r:M,0<r.val) :
    SmoothTwoTensor (knActualNativeSignedMetric P M ε) := by
  intro p e u v
  let J:=knGenuineProductObservations M
  let f:=fun i:Fin 5=>(J i∘e.symm)
  have D : ContMDiffOn (modelWithCornersSelf ℝ SpaceTimeModel) STModel ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have F (i:Fin 5) : ContDiffOn ℝ ∞ (f i) e.target := by
    have M : ContMDiffOn STModel RModel ∞ (J i) univ := (C i).contMDiffOn
    exact contMDiffOn_iff_contDiffOn.mp (M.comp D (fun _ _=>mem_univ _))
  have E (z:SpaceTimeModel) (Z:z∈e.target) :
      MDifferentiableAt (modelWithCornersSelf ℝ SpaceTimeModel) STModel e.symm z :=
    (D.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds Z)).mdifferentiableAt (by simp)
  let L:=fun i (w:SpaceTimeModel) z=>fderiv ℝ (f i) z w
  have H (i:Fin 5) (z:SpaceTimeModel) (Z:z∈e.target) (w:SpaceTimeModel) :
      L i w z=mfderiv STModel RModel (J i) (e.symm z)
        (mfderiv (modelWithCornersSelf ℝ SpaceTimeModel) STModel e.symm z w) := by
    unfold L f
    rw [←mfderiv_eq_fderiv,mfderiv_comp z ((C i).contMDiffAt.mdifferentiableAt (by simp)) (E z Z)]
    rfl
  have Q (i:Fin 5) (z:SpaceTimeModel) (Z:z∈e.target) (w:SpaceTimeModel) :
      ContDiffAt ℝ ∞ (L i w) z :=
    (((F i z Z).contDiffAt ((isOpen_extChartAt_target p).mem_nhds Z)).fderiv_right (m:=∞) (by simp)).clm_apply
      contDiffAt_const
  let n:=fun (i:Fin 3) z=>f i.succ.succ z
  let r:=f 1
  let W:=fun i:Fin 3=>L i.succ.succ u
  let V:=fun i:Fin 3=>L i.succ.succ v
  let O:=fun z=>wholeSphereKNSignedCollarMetric (radialA P (r z)) P.spin (radialDelta P (r z)) ε
    (fun i=>n i z) ((L 0 u z,L 1 u z),fun i=>W i z) ((L 0 v z,L 1 v z),fun i=>V i z)
  have OC : ContDiffOn ℝ ∞ O e.target := by
    intro z Z
    have a (i:Fin 5) := (F i z Z).contDiffAt ((isOpen_extChartAt_target p).mem_nhds Z)
    exact (kn_actual_native_signed_metric_rational_rows_contDiffAt P ε z r n (L 0 u) (L 0 v) (L 1 u) (L 1 v) W V
      (a 1) (fun i=>a i.succ.succ) (Q 0 z Z u) (Q 0 z Z v) (Q 1 z Z u) (Q 1 z Z v)
      (fun i=>Q i.succ.succ z Z u) (fun i=>Q i.succ.succ z Z v) (R (e.symm z).2.1)).contDiffWithinAt
  apply OC.congr
  intro z Z
  let x:=e.symm z
  let A:=mfderiv (modelWithCornersSelf ℝ SpaceTimeModel) STModel e.symm z
  have Vread (w:SpaceTimeModel) :
      knActualNativeOpenVelocity M x (A w)=((L 0 w z,L 1 w z),fun i=>L i.succ.succ w z) := by
    apply Prod.ext
    · exact Prod.ext (H 0 z Z w).symm (H 1 z Z w).symm
    · exact funext (fun i=>(H i.succ.succ z Z w).symm)
  change knActualWholeSphereSignedBilinear (radialA P (r z)) P.spin (radialDelta P (r z)) ε
    (fun i=>n i z) (knActualNativeOpenVelocity M x (A u)) (knActualNativeOpenVelocity M x (A v))=O z
  rw [Vread,Vread]
  exact (kn_actual_bundled_whole_sphere_metrics_read_exactly (radialA P (r z)) P.spin
    (radialDelta P (r z)) ε (fun i=>n i z) _ _).2

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_signed_metric_rational_rows_contDiffAt
#print axioms EMClassification.KNConverse.kn_actual_native_signed_metric_is_smooth_in_every_ambient_chart

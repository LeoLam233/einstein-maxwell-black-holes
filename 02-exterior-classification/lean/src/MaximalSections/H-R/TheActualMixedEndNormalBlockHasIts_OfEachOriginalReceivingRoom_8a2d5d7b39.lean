import C30RTod5TheFullFourDimensionalMixedAxisLimitTransformsAcrossTheSameOriginalPositiveOrbitWithItsTwoNormalColumnsUnchanged
import C30RTod5TheTrueMixedRindlerMetricAtTheRealOrCompletedAxisSuppliesItsSmoothSymmetricPositiveMaterialScreenR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The real/completed physical two-axis Gram in a receiving chart
has the true normalized normal block at every angle in its overlap,
not merely at the chart's chosen center. A second true room centered
at the label gives the zero-axis law. It is pulled back through the
actual positive splice, so no extension point of M is introduced. -/
theorem c30rTod5_the_same_mixed_room_has_the_original_rindler_normal_block_and_its_own_screen_at_every_actual_overlap_label
    (H:ClassificationInput (M:=M) (S:=S))
    {C:Type*}[TopologicalSpace C](G:Ω×C→M)(κ:ℝ)(i y:C)
    (A:OriginalCountedPhysicalRindlerPatch H G κ i)
    (B:OriginalCountedPhysicalRindlerPatch H G κ y)
    (Y:y∈A.near)(ds:DifferentiableAt ℝ (B.θ ∘ A.θ.symm:Ω→Ω) (A.θ y)):
    let L:=c30rTod5GenuineMixedAngularInjection
    let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ y)
    ∀u v:E,chartB A.g (L (A.θ y)) u v=(u 0*v 1+u 1*v 0)/2+γ (u 2,u 3) (v 2,v 3) :=by
  intro L γ u v
  let D:=fderiv ℝ (B.θ ∘ A.θ.symm:Ω→Ω) (A.θ y)
  let T:=c30rTod5MixedFullPhysicalAngularRechart D
  have expr(w:E):T w=w 0 • eAxis 0+w 1 • eAxis 1+L (D (w 2,w 3)):=rfl
  have lc(a:Ω): (L a) 0=0 ∧ (L a) 1=0 ∧ ((L a) 2,(L a) 3)=a:=by
    rcases a with ⟨a,b⟩
    simp [L,c30rTod5GenuineMixedAngularInjection,eAxis]
  have first(w:E):(T w) 0=w 0:=by
    rw [expr]
    change ((w 0 • eAxis 0+w 1 • eAxis 1+L (D (w 2,w 3))) 0)=_
    simp [eAxis,(lc (D (w 2,w 3))).1]
  have second(w:E):(T w) 1=w 1:=by
    rw [expr]
    change ((w 0 • eAxis 0+w 1 • eAxis 1+L (D (w 2,w 3))) 1)=_
    simp [eAxis,(lc (D (w 2,w 3))).2.1]
  have screen(w:E):((T w) 2,(T w) 3)=D (w 2,w 3):=by
    rw [expr]
    have q:=lc (D (w 2,w 3))
    simpa [eAxis] using q.2.2
  have preserve(a:Ω):T (L a)=L (D a):=by
    rw [expr,(lc a).1,(lc a).2.1,(lc a).2.2,zero_smul,zero_smul,zero_add,zero_add]
  have eq(p q:E):chartB B.g (L (B.θ y)) (T p) (T q)=chartB A.g (L (A.θ y)) p q:=
    c30rTod5_two_actual_mixed_rindler_charts_have_the_same_full_original_normal_and_angular_gram_at_each_actual_shared_label
      H G κ A B y Y B.center ds p q
  have normal:chartB B.g (L (B.θ y)) (T u) (T v)=
      ((T u) 0*(T v) 1+(T u) 1*(T v) 0)/2+
        chartB B.g (L (B.θ y)) (L ((T u) 2,(T u) 3)) (L ((T v) 2,(T v) 3)):=
    B.true_block.1 (T u) (T v)
  have foot:=eq (L (u 2,u 3)) (L (v 2,v 3))
  rw [preserve,preserve] at foot
  change chartB A.g (L (A.θ y)) u v=(u 0*v 1+u 1*v 0)/2+chartB A.g (L (A.θ y)) (L (u 2,u 3)) (L (v 2,v 3))
  rw [←eq u v,normal,first,first,second,second,screen,screen,foot]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_mixed_room_has_the_original_rindler_normal_block_and_its_own_screen_at_every_actual_overlap_label

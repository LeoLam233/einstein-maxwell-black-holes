import TOD2_NORM_GAUSS_CHAIN_R2

/-! C30R §2: Gauss and Codazzi are the actual ambient curvature
of the same immersion. The tangential connection and second
fundamental form are the true germ projections; no exterior
Einstein equations are added to this differential identity. -/
namespace EMClassification
open Set Function Filter
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 3700000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normCutIntrinsicR (L : E→E→E→E) (x A B C : E) : E :=
  fderiv ℝ (fun y=>L y B C) x A-fderiv ℝ (fun y=>L y A C) x B+
    L x A (L x B C)-L x B (L x A C)

def normCutCodazziNormal (L : E→E→E→E) (K : E→E→E→ℝ) (x A B C : E) : ℝ :=
  fderiv ℝ (fun y=>K y B C) x A-fderiv ℝ (fun y=>K y A C) x B+
    K x A (L x B C)-K x B (L x A C)

theorem norm_cut_genuine_curvature_split
    (G : Cov2) (j N : E→F) (L : E→E→E→E) (K : E→E→E→ℝ)
    (x A B C : E) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (2+1) j x) (hN : DifferentiableAt ℝ N x)
    (hL : ∀U V,DifferentiableAt ℝ (fun y=>L y U V) x)
    (hK : ∀U V,DifferentiableAt ℝ (fun y=>K y U V) x)
    (split : ∀ᶠ y in 𝓝 x,∀U V,immersionSecond G j y U V=
      (fderiv ℝ j y) (L y U V)+K y U V • N y) :
    normChartCurvature G (j x) (fderiv ℝ j x A) (fderiv ℝ j x B) (fderiv ℝ j x C)=
      (fderiv ℝ j x) (normCutIntrinsicR L x A B C)+
        normCutCodazziNormal L K x A B C • N x+
      (K x B C • normCutPullNabla G j N x A-K x A C • normCutPullNabla G j N x B) := by
  have hj₂ : ContDiffAt ℝ (1+1) j x := hj.of_le (by decide)
  have T : ContDiffAt ℝ (1+1) (fun y=>fderiv ℝ j y C) x :=
    (hj.fderiv_right (m:=2) (by decide)).clm_apply contDiffAt_const
  let W := fun y=>fderiv ℝ j y C
  have hJ : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ (fderiv ℝ j) y :=
    ((hj.fderiv_right (m:=2) (by decide)).eventually (by decide)).mono
      (fun _ Q=>Q.differentiableAt (by decide))
  have hW (U : E) (y : E) (jdiff : DifferentiableAt ℝ (fderiv ℝ j) y) :
      normCutPullNabla G j W y U=immersionSecond G j y U C := by
    have q := ((norm_cut_line_derivative (fderiv ℝ j) (A:=U) jdiff).clm_apply
        (hasDerivAt_const (0:ℝ) C))
    simp only [map_zero,add_zero] at q
    have h := (norm_cut_line_derivative W (A:=U) (jdiff.clm_apply
      (differentiableAt_const C))).unique q
    unfold normCutPullNabla
    rw [h,immersionSecond_apply]
  have D (U V : E) :
      normCutPullNabla G j (fun y=>normCutPullNabla G j W y V) x U=
      (fderiv ℝ j x) (fderiv ℝ (fun y=>L y V C) x U+L x U (L x V C))+
      (fderiv ℝ (fun y=>K y V C) x U+K x U (L x V C)) • N x+
      K x V C • normCutPullNabla G j N x U := by
    have near : (fun y=>normCutPullNabla G j W y V)=ᶠ[𝓝 x]
      (fun y=>(fderiv ℝ j y) (L y V C)+K y V C • N y) := by
      filter_upwards [split,hJ] with y S Y
      rw [hW V y Y,S]
    rw [norm_cut_pull_nabla_congr G j _ _ x U near]
    have mJ := (hj₂.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
    rw [norm_cut_pull_nabla_add G j (fun y=>(fderiv ℝ j y) (L y V C)) (fun y=>K y V C • N y) x U (mJ.clm_apply (hL V C)) ((hK V C).smul hN),
      norm_cut_pull_moving_tangents G j _ x U hj₂ (hL V C),
      norm_cut_pull_nabla_smul G j N _ x U hN (hK V C),split.self_of_nhds,
      map_add,add_smul]
    abel
  rw [←norm_cut_actual_ambient_curvature_pullback G j W x A B M hj₂ T,D,D]
  unfold normCutIntrinsicR normCutCodazziNormal
  simp only [map_sub,map_add,sub_smul,add_smul]
  abel

theorem norm_cut_gauss_and_codazzi_same_field
    (G : Cov2) (j N : E→F) (L : E→E→E→E) (K : E→E→E→ℝ)
    (x A B C D : E) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (2+1) j x) (hN : DifferentiableAt ℝ N x)
    (hL : ∀U V,DifferentiableAt ℝ (fun y=>L y U V) x)
    (hK : ∀U V,DifferentiableAt ℝ (fun y=>K y U V) x)
    (split : ∀ᶠ y in 𝓝 x,∀U V,immersionSecond G j y U V=
      (fderiv ℝ j y) (L y U V)+K y U V • N y)
    (orth : ∀ᶠ y in 𝓝 x,∀U,chartB G (j y) (N y) (fderiv ℝ j y U)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)= -1) :
    let J := fderiv ℝ j x
    let g := chartB G (j x)
    let R := normChartCurvature G (j x) (J A) (J B) (J C)
    g R (J D)=g (J (normCutIntrinsicR L x A B C)) (J D)+K x B C*K x A D-K x A C*K x B D ∧
      -(g (N x) R)=normCutCodazziNormal L K x A B C := by
  dsimp only
  have dN (U V : E) : chartB G (j x) (normCutPullNabla G j N x U) (fderiv ℝ j x V)=K x U V := by
    rw [norm_cut_normal_pairing_transport G j N x U V M (hj.of_le (by decide)) hN
      (orth.mono (fun _ h=>h V)),split.self_of_nhds]
    simp only [map_add,map_smul,smul_eq_mul,orth.self_of_nhds,unit.self_of_nhds]
    ring
  have nN (U : E) : chartB G (j x) (N x) (normCutPullNabla G j N x U)=0 :=
    norm_cut_normal_derivative_tangent G j N x U M (hj.differentiableAt (by decide)) hN unit
  rw [norm_cut_genuine_curvature_split G j N L K x A B C M hj hN hL hK split]
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,
    orth.self_of_nhds,unit.self_of_nhds,dN,nN]
  constructor <;> ring

end
end EMClassification
#print axioms EMClassification.norm_cut_genuine_curvature_split
#print axioms EMClassification.norm_cut_gauss_and_codazzi_same_field

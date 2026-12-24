import TOD2_NORM_GAUSS_PULL_R5

/-! Moving source tangent and timelike normal differentiated by
the same pulled ambient connection. This is the actual second
calculus used in the Gauss and Codazzi identity. -/
namespace EMClassification
open Set Function Filter
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 3100000
local notation "F" => SpaceTimeModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_cut_pull_nabla_smul (G : Cov2) (j V : E→F) (f : E→ℝ) (x A : E)
    (hV : DifferentiableAt ℝ V x) (hf : DifferentiableAt ℝ f x) :
    normCutPullNabla G j (fun y=>f y • V y) x A=
      (fderiv ℝ f x A) • V x+f x • normCutPullNabla G j V x A := by
  have d := (norm_cut_line_derivative f (A:=A) hf).smul (norm_cut_line_derivative V (A:=A) hV)
  let r := normCutLine x A
  have r0 : normCutLine x A 0=x := by simp [normCutLine]
  simp only [Function.comp_apply,r0] at d
  have q : fderiv ℝ (fun y=>f y • V y) x A=
      f x • fderiv ℝ V x A+(fderiv ℝ f x A) • V x :=
    (norm_cut_line_derivative (fun y=>f y • V y) (A:=A) (hf.smul hV)).unique d
  unfold normCutPullNabla
  rw [q,map_smul,smul_add]
  abel

theorem norm_cut_pull_nabla_add (G : Cov2) (j V W : E→F) (x A : E)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    normCutPullNabla G j (fun y=>V y+W y) x A=
      normCutPullNabla G j V x A+normCutPullNabla G j W x A := by
  have q : HasFDerivAt (fun y=>V y+W y) (fderiv ℝ V x+fderiv ℝ W x) x :=
    hV.hasFDerivAt.add hW.hasFDerivAt
  unfold normCutPullNabla
  rw [q.fderiv,add_apply,map_add]
  abel

theorem norm_cut_pull_nabla_congr (G : Cov2) (j V W : E→F) (x A : E)
    (h : V=ᶠ[𝓝 x] W) : normCutPullNabla G j V x A=normCutPullNabla G j W x A := by
  unfold normCutPullNabla
  rw [h.fderiv_eq,h.eq_of_nhds]

theorem norm_cut_pull_moving_tangents (G : Cov2) (j : E→F) (Z : E→E) (x A : E)
    (hj : ContDiffAt ℝ (1+1) j x) (hZ : DifferentiableAt ℝ Z x) :
    normCutPullNabla G j (fun y=>fderiv ℝ j y (Z y)) x A =
      fderiv ℝ j x (fderiv ℝ Z x A)+immersionSecond G j x A (Z x) := by
  let r := normCutLine x A
  have r0 : normCutLine x A 0=x := by simp [normCutLine]
  have H : DifferentiableAt ℝ (fderiv ℝ j) x := (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have D := (norm_cut_line_derivative (fderiv ℝ j) (A:=A) H).clm_apply (norm_cut_line_derivative Z (A:=A) hZ)
  simp only [Function.comp_apply,r0] at D
  have p : fderiv ℝ (fun y=>fderiv ℝ j y (Z y)) x A =
      fderiv ℝ (fderiv ℝ j) x A (Z x)+(fderiv ℝ j x) (fderiv ℝ Z x A) :=
    (norm_cut_line_derivative _ (A:=A) (H.clm_apply hZ)).unique D
  unfold normCutPullNabla
  rw [immersionSecond_apply,p]
  abel

theorem norm_cut_normal_pairing_transport (G : Cov2) (j N : E→F) (x A B : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x)
    (orth : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (fderiv ℝ j y B)=0) :
    chartB G (j x) (normCutPullNabla G j N x A) (fderiv ℝ j x B)=
      -chartB G (j x) (N x) (immersionSecond G j x A B) := by
  let r := normCutLine x A
  have r0 : normCutLine x A 0=x := by simp [normCutLine]
  have hR : HasDerivAt r A 0 := normCutLine_jet x A
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x := (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hB := (norm_cut_line_derivative (fderiv ℝ j) (A:=A) dJ).clm_apply (hasDerivAt_const (0:ℝ) B)
  simp only [map_zero,add_zero] at hB
  have hD := M.pair_deriv (norm_cut_line_derivative j (A:=A) (hj.differentiableAt (by decide)))
    (show (j∘r) 0=j x from congrArg j r0) (norm_cut_line_derivative N (A:=A) hN) hB
  simp only [Function.comp_apply,r0,←immersionSecond_apply] at hD
  have Y : (fun t=>chartB G (j (r t)) (N (r t)) (fderiv ℝ j (r t) B))=ᶠ[𝓝 (0:ℝ)] (fun _=>0) :=
    hR.continuousAt.eventually (show ∀ᶠ y in 𝓝 (r 0),chartB G (j y) (N y) (fderiv ℝ j y B)=0 by rwa [show r 0=x from r0])
  have E := hD.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq Y)
  exact eq_neg_of_add_eq_zero_left E

theorem norm_cut_normal_derivative_tangent (G : Cov2) (j N : E→F) (x A : E)
    (M : MetricConnectionAt G (j x)) (hj : DifferentiableAt ℝ j x)
    (hN : DifferentiableAt ℝ N x)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)= -1) :
    chartB G (j x) (N x) (normCutPullNabla G j N x A)=0 := by
  let r := normCutLine x A
  have r0 : normCutLine x A 0=x := by simp [normCutLine]
  have d := norm_cut_line_derivative N (A:=A) hN
  have hD := M.pair_deriv (norm_cut_line_derivative j (A:=A) hj)
    (show (j∘r) 0=j x from congrArg j r0) d d
  simp only [Function.comp_apply,r0] at hD
  have Y : (fun t=>chartB G (j (r t)) (N (r t)) (N (r t)))=ᶠ[𝓝 (0:ℝ)] (fun _=> -1) :=
    (normCutLine_jet x A).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (r 0),chartB G (j y) (N y) (N y)= -1 by rwa [show r 0=x from r0])
  have Q := hD.unique ((hasDerivAt_const (0:ℝ) (-1:ℝ)).congr_of_eventuallyEq Y)
  change chartB G (j x) (normCutPullNabla G j N x A) (N x)+
    chartB G (j x) (N x) (normCutPullNabla G j N x A)=0 at Q
  rw [M.symm (normCutPullNabla G j N x A)] at Q
  linarith only [Q]

end
end EMClassification
#print axioms EMClassification.norm_cut_pull_moving_tangents
#print axioms EMClassification.norm_cut_normal_pairing_transport
#print axioms EMClassification.norm_cut_normal_derivative_tangent

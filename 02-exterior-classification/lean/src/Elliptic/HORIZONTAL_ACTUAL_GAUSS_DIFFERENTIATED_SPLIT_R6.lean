import TOD4_HORIZONTAL_ACTUAL_GAUSS_MOVING_CURVATURE_R7
import TOD4_GRAPH_ACTUAL_ANGLE_NORMAL_TRACE_R2
import TOD4_HORIZONTAL_GAUSS_CONTORSION_R2

/-! True differentiated connection split on the actual
nonintegrable horizontal frame. The derivative of the normal
coefficient disappears only after orthogonal projection; it is
not omitted before differentiating. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualAmbientNabla_eq_cutId (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (x a : SpaceTimeModel) :
    normChartNabla G V x a=normCutPullNabla G id V x a := by
  unfold normChartNabla normCutPullNabla
  simp only [id_eq,fderiv_id,ContinuousLinearMap.id_apply]

theorem actualHorizontal_Gauss_differentiate_split
    (G : Cov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel) (n : SpaceTimeModel→SpaceTimeModel)
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (A : Ix3→Ix3→SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (i j k l : Ix3)
    (he : ∀ b,DifferentiableAt ℝ (e b) x) (hn : DifferentiableAt ℝ n x)
    (hP : ∀ b,DifferentiableAt ℝ (P j k b) x) (hA : DifferentiableAt ℝ (A j k) x)
    (hSplit : (fun y=>normChartNabla G (e k) y (e j y)) =ᶠ[𝓝 x]
      (fun y=>(∑ b : Ix3,P j k b y • e b y)+A j k y • n y))
    (orth : ∀ a b,chartB G x (e a x) (e b x)=(if a=b then 1 else 0))
    (hnl : chartB G x (n x) (e l x)=0)
    (hTang : ∀ b,chartB G x (normChartNabla G (e b) x (e i x)) (e l x)=P i b l x)
    (hNor : chartB G x (normChartNabla G n x (e i x)) (e l x)=A i l x) :
    chartB G x (normChartNabla G (fun y=>normChartNabla G (e k) y (e j y)) x (e i x)) (e l x) =
      fderiv ℝ (P j k l) x (e i x)+(∑ b : Ix3,P j k b x*P i b l x)+A j k x*A i l x := by
  let p := fun y=>∑ b : Ix3,P j k b y • e b y
  let q := fun y=>A j k y • n y
  have pD : DifferentiableAt ℝ p x :=
    DifferentiableAt.fun_sum (fun b _=>(hP b).smul (he b))
  have qD : DifferentiableAt ℝ q x := hA.smul hn
  rw [actualAmbientNabla_eq_cutId,norm_cut_pull_nabla_congr G id _ _ x (e i x) hSplit]
  rw [norm_cut_pull_nabla_add G id p q x (e i x) pD qD,
    actualGraph_pull_nabla_finset Finset.univ G id (fun b y=>P j k b y • e b y) x (e i x)
      (fun b _=>(hP b).smul (he b)),
    norm_cut_pull_nabla_smul G id n (A j k) x (e i x) hn hA]
  have S (b : Ix3) := norm_cut_pull_nabla_smul G id (e b) (P j k b) x (e i x) (he b) (hP b)
  simp_rw [S,←actualAmbientNabla_eq_cutId]
  simp only [map_add,map_sum,map_smul,add_apply,_root_.sum_apply,smul_apply,smul_eq_mul,orth,
    hnl,hTang,hNor,mul_zero,zero_add,Finset.sum_add_distrib,mul_ite,mul_one]
  simp

theorem actualHorizontal_Gauss_true_four_slots
    (G : Cov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel) (n Y : SpaceTimeModel→SpaceTimeModel)
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (A : Ix3→Ix3→SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (hR : ∀ i,ContDiffAt ℝ (1+1) (e i) x)
    (Ω : Ix3→Ix3→ℝ) (hΩ : ∀ i j,chartTrueFieldBracket (e i) (e j) x=Ω i j • Y x)
    (hSplit : ∀ i j,(fun y=>normChartNabla G (e j) y (e i y)) =ᶠ[𝓝 x]
      (fun y=>(∑ b : Ix3,P i j b y • e b y)+A i j y • n y))
    (orth : ∀ a b,chartB G x (e a x) (e b x)=(if a=b then 1 else 0))
    (hnl : ∀ l,chartB G x (n x) (e l x)=0)
    (hP : ∀ i j k,DifferentiableAt ℝ (P i j k) x)
    (hA : ∀ i j,DifferentiableAt ℝ (A i j) x) (hn : DifferentiableAt ℝ n x)
    (hNor : ∀ i l,chartB G x (normChartNabla G n x (e i x)) (e l x)=A i l x)
    (i j k l : Ix3) :
    chartB G x (normChartCurvature G x (e i x) (e j x) (e k x)) (e l x) =
      fderiv ℝ (P j k l) x (e i x)-fderiv ℝ (P i k l) x (e j x) +
      (∑ b : Ix3,P j k b x*P i b l x)-(∑ b : Ix3,P i k b x*P j b l x)+
      A j k x*A i l x-A i k x*A j l x-
      Ω i j*chartB G x (normChartNabla G (e k) x (Y x)) (e l x) := by
  have he (i : Ix3) := (hR i).differentiableAt (by decide)
  have hT (a b c : Ix3) : chartB G x (normChartNabla G (e b) x (e a x)) (e c x)=P a b c x := by
    have z : normChartNabla G (e b) x (e a x)=(∑ i : Ix3,P a b i x • e i x)+A a b x • n x :=
      (hSplit a b).self_of_nhds
    rw [z]
    simp only [map_add,map_sum,map_smul,add_apply,_root_.sum_apply,smul_apply,smul_eq_mul,
      orth,hnl,mul_zero,add_zero,mul_ite,mul_one]
    simp
  rw [actualHorizontalCurvature_true_vertical_term G e Y x M hR Ω hΩ i j k l,
    actualHorizontal_Gauss_differentiate_split G e n P A x i j k l he hn (hP j k) (hA j k)
      (hSplit j k) orth (hnl l) (fun b=>hT i b l) (hNor i l),
    actualHorizontal_Gauss_differentiate_split G e n P A x j i k l he hn (hP i k) (hA i k)
      (hSplit i k) orth (hnl l) (fun b=>hT j b l) (hNor j l)]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_Gauss_differentiate_split
#print axioms EMClassification.Tod4.actualHorizontal_Gauss_true_four_slots
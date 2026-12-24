import TOD2_NORM_ACTUAL_TRUE_HEIGHT_HISTORY_DOMAIN_R5

/-! The genuine C² graph built by the radial lift annihilates
the original b in its radial direction, including at x=0. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2100000
local notation "X" => NormPlane

def normActualRadialGraphOffset (q : X→ℝ→X) (Z : ℝ) (v : X→ℝ) (x : X) : X :=
  (fderiv ℝ v x (1,0)+(q x (Z+v x)).1,
   fderiv ℝ v x (0,1)+(q x (Z+v x)).2)

theorem norm_true_radial_graph_annihilation_of_endpoint
    (q : X→ℝ→X) (Z : ℝ) (v : X→ℝ) (reg : ContDiff ℝ 2 v)
    (atOne : ∀x:X,HasDerivAt (fun t:ℝ=>v (t • x))
      (polarHeightField q Z x 1 (v x)) 1) :
    ∀x:X,x.1*(normActualRadialGraphOffset q Z v x).1+x.2*(normActualRadialGraphOffset q Z v x).2=0 := by
  intro x
  let V := fderiv ℝ v x
  have ds : HasDerivAt (fun t:ℝ=>t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hv : HasFDerivAt v V ((1:ℝ) • x) := by
    rw [one_smul]
    exact (reg.differentiable (by decide) x).hasFDerivAt
  have d := (hv.comp_hasDerivAt 1 ds).unique (atOne x)
  change V x=polarHeightField q Z x 1 (v x) at d
  have read : V x=x.1*V (1,0)+x.2*V (0,1) := by
    have e : x=x.1 • ((1,0):X)+x.2 • ((0,1):X) := by
      ext <;> simp
    calc
      V x=V (x.1 • ((1,0):X)+x.2 • ((0,1):X)) := congrArg V e
      _=_ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [read] at d
  unfold polarHeightField at d
  rw [one_smul] at d
  unfold normActualRadialGraphOffset
  dsimp only
  change x.1*(V (1,0)+(q x (Z+v x)).1)+x.2*(V (0,1)+(q x (Z+v x)).2)=0
  linarith only [d]

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_true_radial_graph_annihilation_of_endpoint

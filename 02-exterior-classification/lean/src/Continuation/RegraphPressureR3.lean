import C30RLead14PhysicalVerticalPressureR2
import C30RLead14PhysicalRegraphGeometryR3
import TOD4_GRAPH_ACTUAL_TILTED_PHYSICAL_NORMAL_UNIT

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- One actual left/right matrix read; its transpose is not silently
changed unless the given covariant metric is genuinely symmetric. -/
theorem c30rLead14_same_metric_pair_reads_the_lowered_normal_axis
    (G : Cov2) (p n : SpaceTimeModel) (S : (G p).transpose=G p) (i : Ix4) :
    chartB G p n (eAxis i)=(G p).mulVec n.ofLp i := by
  have sy (a b : Ix4) : G p a b=G p b a :=
    (congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M b a) S)
  rw [chartB_eval]
  have e (j : Ix4) : eAxis i j=(if j=i then 1 else 0) := rfl
  have term (j : Ix4) : (∑ k : Ix4,G p j k*(n j*eAxis i k))=G p i j*n j := by
    simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [sy j i]
  simp_rw [term]
  rfl

set_option maxHeartbeats 0 in
/-- A normalized positive conormal from the actual normal pays its own
full inverse metric pressure and the written graph unit normal, not
merely an auxiliary pressure lower bound. -/
theorem c30rLead14_true_unit_normal_determines_its_tilted_pressure_exactly
    (G : Cov2) (p : GraphSlopeField) (q N : SpaceTimeModel)
    (S : (G q).transpose=G q) (D : IsUnit (G q).det)
    (L : ℝ) (Lp : 0<L)
    (unit : chartB G q N N= -1)
    (H : ∀ v,chartB G q N v= -L*(∑ d : Ix4,actualFillingTimeGraphConormal (p q) d*v d)) :
    stationaryGraphPressure G p q=L⁻¹^2 ∧ stationaryGraphNormalCoord G p q=N := by
  let A := actualFillingTimeGraphConormal (p q)
  let M := G q
  let Q := M⁻¹
  let u : Ix4→ℝ := N.ofLp
  have low (i : Ix4) : M.mulVec u i= -L*A i := by
    rw [←c30rLead14_same_metric_pair_reads_the_lowered_normal_axis G q N S i,H]
    have e (d : Ix4) : eAxis i d=(if d=i then 1 else 0) := rfl
    change -L*(∑ d : Ix4,A d*(eAxis i) d)=_
    simp [e,mul_ite]
  have low' : M.mulVec u=(-L) • A := funext low
  have ur : u=(-L) • Q.mulVec A := by
    have e := congrArg (fun x : Ix4→ℝ=>Q.mulVec x) low'
    change Q.mulVec (M.mulVec u)=Q.mulVec ((-L) • A) at e
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ D,Matrix.one_mulVec,Matrix.mulVec_smul] at e
    exact e
  have SI : Q.transpose=Q := by
    change ((G q)⁻¹).transpose=(G q)⁻¹
    rw [Matrix.transpose_nonsing_inv,S]
  have P := actualFilling_true_pressure_same_full_conormal_quadratic G p q SI
  change stationaryGraphPressure G p q= -(A ⬝ᵥ Q.mulVec A) at P
  have E : (∑ d : Ix4,A d*N d)= -L*(A ⬝ᵥ Q.mulVec A) := by
    change (∑ d : Ix4,A d*u d)=_
    rw [ur,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    change A d*(-L*(Q.mulVec A d))=_
    ring
  have k := H N
  rw [unit,E] at k
  have K : L^2*(A ⬝ᵥ Q.mulVec A)= -1 := by linear_combination -k
  have pp : stationaryGraphPressure G p q=L⁻¹^2 := by
    rw [P]
    apply (mul_left_cancel₀ (sq_pos_of_pos Lp).ne')
    rw [mul_neg,K,neg_neg,←mul_pow,mul_inv_cancel₀ Lp.ne',one_pow]
  refine ⟨pp,?_⟩
  have sqrt : Real.sqrt (stationaryGraphPressure G p q)=L⁻¹ := by
    rw [pp,Real.sqrt_sq (inv_nonneg.mpr Lp.le)]
  ext i
  rw [actualFilling_true_normal_same_full_conormal_raised G p q i]
  change -(Q.mulVec A i)/Real.sqrt (stationaryGraphPressure G p q)=u i
  rw [sqrt,ur]
  change -(Q.mulVec A i)/L⁻¹=(-L)*Q.mulVec A i
  rw [div_inv_eq_mul]; ring

theorem c30rLead14_actualAxisRepack_symm_reads_all_slots (z : ℝ×SpaceModel) :
    (actualAxisRepack.symm z) 0=z.1 ∧ ∀ i : Ix3,(actualAxisRepack.symm z) i.succ=z.2 i := by
  have H := actualAxisRepack.apply_symm_apply z
  exact ⟨congrArg Prod.fst H,(fun i=>congrArg (fun q : ℝ×SpaceModel=>q.2 i) H)⟩

theorem c30rLead14_actual_graph_conormal_coordinates_read_native_derivative
    (w : SpaceModel→ℝ) (x : SpaceModel) (z : ℝ×SpaceModel) :
    (∑ i : Ix4,actualFillingTimeGraphConormal (fun a=>fderiv ℝ w x (endUnitAxis a)) i*
      (actualAxisRepack.symm z) i)=z.1-fderiv ℝ w x z.2 := by
  rw [Fin.sum_univ_succ]
  obtain ⟨E₀,ES⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots z
  simp only [actualFillingTimeGraphConormal,Fin.cases_zero,Fin.cases_succ,E₀,ES,one_mul]
  have E : fderiv ℝ w x z.2=∑ i : Ix3,z.2 i*fderiv ℝ w x (endUnitAxis i) := by
    conv_lhs => rw [←sum_smul_endUnitAxis z.2]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [E,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 0 in
/-- For the real tilted implicit graph, the same physical normal
determines the coefficient pressure used by the R11 equation. The
needed graph conormal comes from differentiating the actual implicit
level on its real open room. -/
theorem c30rLead14_regraphed_level_and_the_original_normal_pay_its_pressure
    (F : ℝ×SpaceModel→ℝ) (w : SpaceModel→ℝ)
    (U : Set SpaceModel) (Uo : IsOpen U) (x : SpaceModel) (X : x∈U)
    (wD : DifferentiableAt ℝ w x) (FD : DifferentiableAt ℝ F (w x,x))
    (roots : ∀ y∈U,F (w y,y)=0)
    (G : Cov2) (N : SpaceTimeModel) (r : ℝ) (rp : 0<r)
    (Sym : (G (actualAxisRepack.symm (w x,x))).transpose=G (actualAxisRepack.symm (w x,x)))
    (Det : IsUnit (G (actualAxisRepack.symm (w x,x))).det)
    (unit : chartB G (actualAxisRepack.symm (w x,x)) N N= -1)
    (normal : ∀ z : ℝ×SpaceModel,chartB G (actualAxisRepack.symm (w x,x)) N
      (actualAxisRepack.symm z)= -(fderiv ℝ F (w x,x) z)/r)
    (vertical : 0< -chartB G (actualAxisRepack.symm (w x,x)) N (eAxis 0)) :
    let p : GraphSlopeField := fun _ a=>fderiv ℝ w x (endUnitAxis a)
    let q := actualAxisRepack.symm (w x,x)
    let L := -chartB G q N (eAxis 0)
    stationaryGraphPressure G p q=L⁻¹^2 ∧ stationaryGraphNormalCoord G p q=N := by
  intro p q L
  have e : actualAxisRepack.symm (1,0)=eAxis 0 := by
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply,actual_axisRepack_axis0]
  have E : fderiv ℝ F (w x,x) (1,0)/r=L := by
    have b := normal (1,0)
    rw [e] at b
    change chartB G q N (eAxis 0)=_ at b
    dsimp only [L]
    rw [b]
    ring
  apply c30rLead14_true_unit_normal_determines_its_tilted_pressure_exactly G p q N Sym Det L vertical unit
  intro v
  let z := actualAxisRepack v
  have Z : actualAxisRepack.symm z=v := actualAxisRepack.symm_apply_apply v
  have con := c30rLead14_true_level_derivative_in_its_actual_regraph F w U Uo x X wD FD roots z
  have a := c30rLead14_actual_graph_conormal_coordinates_read_native_derivative w x z
  change (∑ i : Ix4,actualFillingTimeGraphConormal (p q) i*(actualAxisRepack.symm z) i)=_ at a
  rw [Z] at a
  have n := normal z
  rw [Z,con] at n
  change chartB G q N v=_ at n
  rw [a,n,←E]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_unit_normal_determines_its_tilted_pressure_exactly
#print axioms EMClassification.Tod4.c30rLead14_regraphed_level_and_the_original_normal_pay_its_pressure

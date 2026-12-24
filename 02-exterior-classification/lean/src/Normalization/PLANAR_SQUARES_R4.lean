import TOD2_NORM_PLANAR_DIV_R3
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Apply actual Green on exhausting squares. Only the canceled
divergence must be integrable, not either summand separately.
The flux estimate comes from true endpoint values at the faces. -/
namespace EMClassification
open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 3300000

theorem killingTail_planar_one_face_price (q : ℝ→ℝ) (R C : ℝ) (hR : 0≤R)
    (cq : ContinuousOn q (Icc (-R) R)) (h : ∀x∈Icc (-R) R,|q x|≤C) :
    |∫x in -R..R,q x|≤2*R*C := by
  have le : -R≤R := neg_le_self hR
  have H := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=q) le
  rw [Real.norm_eq_abs] at H
  apply H.trans
  have a : IntervalIntegrable (fun x=>‖q x‖) volume (-R) R := cq.norm.intervalIntegrable_of_Icc le
  have b : IntervalIntegrable (fun _:ℝ=>C) volume (-R) R := (continuousOn_const : ContinuousOn (fun _:ℝ=>C) (Icc (-R) R)).intervalIntegrable_of_Icc le
  have L := intervalIntegral.integral_mono_on le a b (fun x hx=>by rw [Real.norm_eq_abs]; exact h x hx)
  rw [intervalIntegral.integral_const,smul_eq_mul] at L
  nlinarith only [L]

theorem killingTail_planar_vanishing_actual_square_flux
    (V : NormPlane→NormPlane) (hV : Differentiable ℝ V)
    (hdiv : Integrable (normDiv V)) (δ C : ℝ) (hδ : 0<δ) (_hC : 0≤C)
    (hflux : ∀R:ℝ,1≤R→∀u∈Icc (-R) R,
          |(V (R,u)).1|≤C*R^(-1-δ:ℝ) ∧ |(V (-R,u)).1|≤C*R^(-1-δ:ℝ) ∧
          |(V (u,R)).2|≤C*R^(-1-δ:ℝ) ∧ |(V (u,-R)).2|≤C*R^(-1-δ:ℝ)) :
    ∫p, normDiv V p = 0 := by
  let Q : ℝ→Set NormPlane := fun R=>Icc (-R,-R) (R,R)
  let R : ℕ→ℝ := fun n=>(n:ℝ)+1
  have hR (n : ℕ) : 1≤R n := by dsimp [R]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have bnd (D : ℝ) (h : 1≤D) : |∫p in Q D,normDiv V p|≤8*C*D^(-δ) := by
    have p : 0<D := zero_lt_one.trans_le h
    let f := fun x=> (V x).1
    let g := fun x=> (V x).2
    let fp := fun x=> (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ V x)
    let gp := fun x=> (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ V x)
    have cf : Continuous f := hV.continuous.fst
    have cg : Continuous g := hV.continuous.snd
    have A := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g fp gp
      ((-D,-D):NormPlane) ((D,D):NormPlane)
      ⟨neg_le_self p.le,neg_le_self p.le⟩ cf.continuousOn cg.continuousOn
      (fun x _=>(hV x).hasFDerivAt.fst) (fun x _=>(hV x).hasFDerivAt.snd)
      (by change IntegrableOn (normDiv V) (Q D) (volume : Measure NormPlane); exact hdiv.integrableOn)
    change (∫x in Q D,normDiv V x)=
      (((∫x in -D..D,g (x,D))-(∫x in -D..D,g (x,-D)))+
        ∫y in -D..D,f (D,y))-(∫y in -D..D,f (-D,y)) at A
    rw [A]
    let B := C*D^(-1-δ:ℝ)
    have a₁ := killingTail_planar_one_face_price (fun x=>g (x,D)) D B p.le
      (cg.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t ht=>(hflux D h t ht).2.2.1)
    have a₂ := killingTail_planar_one_face_price (fun x=>g (x,-D)) D B p.le
      (cg.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t ht=>(hflux D h t ht).2.2.2)
    have a₃ := killingTail_planar_one_face_price (fun x=>f (D,x)) D B p.le
      (cf.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht=>(hflux D h t ht).1)
    have a₄ := killingTail_planar_one_face_price (fun x=>f (-D,x)) D B p.le
      (cf.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht=>(hflux D h t ht).2.1)
    have a₁' := abs_le.mp a₁
    have a₂' := abs_le.mp a₂
    have a₃' := abs_le.mp a₃
    have a₄' := abs_le.mp a₄
    have same : 8*D*B=8*C*D^(-δ) := by
      dsimp [B]
      calc
        8*D*(C*D^(-1-δ:ℝ))=8*C*(D^(1:ℝ)*D^(-1-δ:ℝ)) := by rw [Real.rpow_one];ring
        _ = _ := by rw [←Real.rpow_add p];congr 2; ring
    rw [←same]
    exact abs_le.mpr ⟨by linarith only [a₁'.1,a₂'.2,a₃'.1,a₄'.2],
      by linarith only [a₁'.2,a₂'.1,a₃'.2,a₄'.1]⟩
  have inc : Monotone (fun n=>Q (R n)) := by
    intro m n mn
    have h : R m≤R n := by dsimp [R]; exact add_le_add (Nat.cast_le.mpr mn) le_rfl
    exact Icc_subset_Icc ⟨neg_le_neg h,neg_le_neg h⟩ ⟨h,h⟩
  have all : (⋃n,Q (R n))=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (max |x.1| |x.2|)
    have h₁ : |x.1|≤R n := (le_max_left _ _).trans (hn.le.trans (by dsimp [R]; linarith))
    have h₂ : |x.2|≤R n := (le_max_right _ _).trans (hn.le.trans (by dsimp [R]; linarith))
    exact mem_iUnion.mpr ⟨n,⟨⟨(abs_le.mp h₁).1,(abs_le.mp h₂).1⟩,
      ⟨(abs_le.mp h₁).2,(abs_le.mp h₂).2⟩⟩⟩
  have l := tendsto_setIntegral_of_monotone
    (fun n=>(measurableSet_Icc : MeasurableSet (Q (R n)))) inc
    (f:=normDiv V) (by rw [all];exact hdiv.integrableOn)
  rw [all,setIntegral_univ] at l
  have nR : Tendsto R atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun M=>?_ )
    obtain ⟨n,hn⟩ := exists_nat_gt M
    exact ⟨n,fun m hm=>hn.le.trans ((Nat.cast_le.mpr hm).trans (by dsimp [R];linarith))⟩
  have P : Tendsto (fun n=>8*C*(R n)^(-δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using tendsto_const_nhds.mul ((_root_.tendsto_rpow_neg_atTop hδ).comp nR)
  have Z := le_of_tendsto_of_tendsto l.abs P (Eventually.of_forall (fun n=>bnd (R n) (hR n)))
  exact abs_eq_zero.mp (le_antisymm Z (abs_nonneg _))

end
end EMClassification
#print axioms EMClassification.killingTail_planar_one_face_price
#print axioms EMClassification.killingTail_planar_vanishing_actual_square_flux

import C30RSeatEndsTheContinuousAngularNormalizationOfOneActualCompactMaterialTubeGivesACommonPositiveReferenceWidthAndAnExactOriginalBoostOnEveryFibreOfItsOwnBalancedZeroTimeCutR2
import Mathlib.Topology.Baire.Lemmas
open Set Filter Function Topology Metric
open scoped Topology
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
local notation "Ω" => (ℝ×ℝ)
def truePositiveNormalSquare (d:ℝ):Set Ω:=Ioo 0 d ×ˢ Ioo 0 d
def clockedOriginalNormalMove (κ s:ℝ)(n:Ω):Ω:=(Real.exp (κ*s)*n.1,Real.exp (-(κ*s))*n.2)
theorem clockedOriginalNormalMove_add (κ s t:ℝ)(n:Ω):
    clockedOriginalNormalMove κ (s+t) n=clockedOriginalNormalMove κ s (clockedOriginalNormalMove κ t n):=by
  apply Prod.ext
  · change Real.exp (κ*(s+t))*n.1=Real.exp (κ*s)*(Real.exp (κ*t)*n.1)
    rw [mul_add,Real.exp_add,mul_assoc]
  · change Real.exp (-(κ*(s+t)))*n.2=Real.exp (-(κ*s))*(Real.exp (-(κ*t))*n.2)
    rw [mul_add,neg_add,Real.exp_add,mul_assoc]
theorem clockedOriginalNormalMove_zero (κ:ℝ)(n:Ω):clockedOriginalNormalMove κ 0 n=n:=by
  simp [clockedOriginalNormalMove]
private theorem tube_shrink {a b:ℝ}(h:a≤b):truePositiveNormalSquare a⊆truePositiveNormalSquare b:=fun _ z=>⟨⟨z.1.1,z.1.2.trans_le h⟩,⟨z.2.1,z.2.2.trans_le h⟩⟩
/-- Time-by-time uniform angular germs are what compactness of the actual
component gives.  Closed agreement sets in the *real time line* then give a
uniform small-time box.  This never takes a bound on the height of the cut. -/
theorem fixed_finite_boost_times_of_the_same_continuous_original_normal_reader_give_a_common_short_time_interval_on_one_smaller_true_positive_tube
    {C M:Type*}[TopologicalSpace C][TopologicalSpace M][T2Space M](φ:StationaryFlow M)(P:StationaryFlow C)
    (J:Ω×C→M)(κ ε:ℝ)(ep:0<ε)
    (jc:∀n∈truePositiveNormalSquare ε,∀y,ContinuousAt J (n,y))
    (fc:∀p,Continuous (fun s:ℝ=>φ.eval s p))(pc:∀y,Continuous (fun s:ℝ=>P.eval s y))
    (each:∀s:ℝ,∃d>0,∀n∈truePositiveNormalSquare d,∀y,φ.eval s (J (n,y))=J (clockedOriginalNormalMove κ s n,P.eval s y)):
    ∃d>0,∃h>0,d≤ε ∧ ∀s:ℝ,|s|<h→∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
      φ.eval s (J (n,y))=J (clockedOriginalNormalMove κ s n,P.eval s y):=by
  classical
  let b:=fun m:ℕ=>ε/((m:ℝ)+1)
  have bp(m:ℕ):0<b m:=div_pos ep (by positivity)
  have be(m:ℕ):b m≤ε:=by apply (div_le_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr; nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  let R:=fun m:ℕ=>truePositiveNormalSquare (b m)
  let G:=clockedOriginalNormalMove κ
  have gc(n:Ω):Continuous (fun s:ℝ=>G s n):=by unfold G clockedOriginalNormalMove;fun_prop
  have op(m:ℕ):IsOpen (R m):=isOpen_Ioo.prod isOpen_Ioo
  let Z:=fun m:ℕ=>{s:ℝ|∀n∈R m,∀y:C,G s n∈R m→φ.eval s (J (n,y))=J (G s n,P.eval s y)}
  have closed(m:ℕ):IsClosed (Z m):=by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    change ¬∀n∈R m,∀y:C,G s n∈R m→φ.eval s (J (n,y))=J (G s n,P.eval s y) at hs
    push_neg at hs
    obtain ⟨n,N,y,A,ne⟩:=hs
    let a:=fun t:ℝ=>φ.eval t (J (n,y))
    let f:=fun t:ℝ=>(G t n,P.eval t y)
    have ctr:Continuous f:=(gc n).prodMk (pc y)
    have cc:ContinuousAt (J∘f) s:=(jc _ (tube_shrink (be m) A) _).comp (f:=f) ctr.continuousAt
    have tot:ContinuousAt (fun t:ℝ=>(a t,J (f t))) s:=((fc _).continuousAt).prodMk cc
    have neq:∀ᶠ t in 𝓝 s,a t≠J (f t):=tot.eventually (isClosed_diagonal.isOpen_compl.mem_nhds ne)
    filter_upwards [(gc n).continuousAt.eventually ((op m).mem_nhds A),neq] with t yes no
    exact fun membership=>no (membership n N y yes)
  have cov:(⋃m,Z m)=univ:=by
    apply eq_univ_of_forall
    intro s
    obtain ⟨d,dp,rule⟩:=each s
    obtain ⟨m,lt⟩:=exists_nat_gt (ε/d)
    have md:ε<(m:ℝ)*d:=(div_lt_iff₀ dp).mp lt
    have bd:b m≤d:=by apply (div_le_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr;nlinarith
    exact mem_iUnion.mpr ⟨m,fun n h y _=>rule n (tube_shrink bd h) y⟩
  obtain ⟨m,s₀,si⟩:=nonempty_interior_of_iUnion_of_closed closed cov
  obtain ⟨h,hp,ball⟩:=Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds si)
  let B:=max 1 (max (Real.exp (κ*(-s₀))) (Real.exp (-(κ*(-s₀)))))
  have B1:1≤B:=le_max_left _ _
  have Bp:0<B:=lt_of_lt_of_le zero_lt_one B1
  let d:=b m/B
  have dp:0<d:=div_pos (bp m) Bp
  have db:d≤b m:=by apply (div_le_iff₀ Bp).mpr; simpa only [mul_one] using (mul_le_mul_of_nonneg_left B1 (bp m).le)
  refine ⟨d,dp,h,hp,db.trans (be m),?_⟩
  intro s sh n N moving y
  let n₀:=G (-s₀) n;let y₀:=P.eval (-s₀) y
  have N₀:n₀∈R m:=by
    have a:Real.exp (κ*(-s₀))≤B:=(le_max_left _ _).trans (le_max_right _ _)
    have b':Real.exp (-(κ*(-s₀)))≤B:=(le_max_right _ _).trans (le_max_right _ _)
    change (0<Real.exp (κ*(-s₀))*n.1 ∧ _<b m) ∧ (0<Real.exp (-(κ*(-s₀)))*n.2 ∧ _<b m)
    refine ⟨⟨mul_pos (Real.exp_pos _) N.1.1,?_⟩,⟨mul_pos (Real.exp_pos _) N.2.1,?_⟩⟩
    · exact (mul_le_mul_of_nonneg_right a N.1.1.le).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ Bp).mp N.1.2)
    · exact (mul_le_mul_of_nonneg_right b' N.2.1.le).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ Bp).mp N.2.2)
  have ns:G s₀ n₀=n:=by change clockedOriginalNormalMove κ s₀ (clockedOriginalNormalMove κ (-s₀) n)=_;rw [←clockedOriginalNormalMove_add,add_neg_cancel,clockedOriginalNormalMove_zero]
  have ys:P.eval s₀ y₀=y:=by change P.eval s₀ (P.eval (-s₀) y)=_;rw [←P.add,add_neg_cancel,P.zero]
  have nm:G (s+s₀) n₀=G s n:=by change clockedOriginalNormalMove κ (s+s₀) n₀=_;rw [clockedOriginalNormalMove_add,show clockedOriginalNormalMove κ s₀ n₀=n from ns]
  have ym:P.eval (s+s₀) y₀=P.eval s y:=by rw [P.add,ys]
  have at0:s₀∈Z m:=interior_subset si
  have ats:s+s₀∈Z m:=interior_subset (ball (by simpa only [Metric.mem_ball,Real.dist_eq,add_sub_cancel_right] using sh))
  have t₀:=at0 n₀ N₀ y₀ (ns.symm ▸ tube_shrink db N)
  have t₁:=ats n₀ N₀ y₀ (nm.symm ▸ tube_shrink db moving)
  rw [ns,ys] at t₀
  rw [φ.add,t₀,nm,ym] at t₁
  exact t₁
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.fixed_finite_boost_times_of_the_same_continuous_original_normal_reader_give_a_common_short_time_interval_on_one_smaller_true_positive_tube

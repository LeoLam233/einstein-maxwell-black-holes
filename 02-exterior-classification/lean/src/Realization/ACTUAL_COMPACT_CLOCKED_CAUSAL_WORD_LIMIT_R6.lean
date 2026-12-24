import TOD2_REALIZATION_ACTUAL_NORMAL_ROOM_LIFT_AND_CLOCKED_WORD_R6

namespace EMClassification
open Set Filter Function Metric
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]

set_option maxHeartbeats 1300000 in
theorem actual_compact_clocked_causal_words_limit_endpoints
    (g:MetricField M) (hg:SmoothTwoTensor g) (hL:LorentzSignature g)
    (V:(x:M)→TVec x) (hV:ContinuousDirection V)
    (time:∀x,g x (V x) (V x)<0) (D:Set M) (hD:IsOpen D)
    (K:Set D) (KC:IsCompact K)
    (γ:ℕ→ActualClockUnitInterval→D) (InK:∀n t,γ n t∈K)
    (CP:∀n,ActualClockedCausalPath g V D (γ n))
    (L:ℝ) (L0:0≤L) (Lip:∀n s t,dist (γ n s) (γ n t)≤L*dist s t)
    (a b:D)
    (A:Tendsto (fun n=>γ n ⟨0,le_rfl,zero_le_one⟩) atTop (𝓝 a))
    (B:Tendsto (fun n=>γ n ⟨1,zero_le_one,le_rfl⟩) atTop (𝓝 b)) :
    CausalIn g V D a b := by
  classical
  have H (x:D) := actual_original_normal_neighborhood_causal_word_limit g hg hL V hV time D hD x
  choose N ON Nx sub room using H
  let U (x:D) : Set D := Subtype.val ⁻¹' N x
  have oU (x:D) : IsOpen (U x) := (ON x).preimage continuous_subtype_val
  have cov : K⊆⋃x:D,U x := fun x _=>mem_iUnion.mpr ⟨x,Nx x⟩
  obtain ⟨δ,δ0,Boxes⟩ := lebesgue_number_lemma_of_metric KC oU cov
  have D0 : 0<2*(L+1) := by linarith only [L0]
  obtain ⟨n,ns⟩ := exists_nat_one_div_lt (div_pos δ0 D0)
  let m:=n+1
  have m0 : (0:ℝ)<m := by exact_mod_cast Nat.zero_lt_succ n
  have hmesh : (1:ℝ)/m<δ/(2*(L+1)) := by simpa only [m,Nat.cast_succ] using ns
  have sml : L*((1:ℝ)/m)<δ/2 := by
    have a := (lt_div_iff₀ D0).mp hmesh
    have b : 0≤(1:ℝ)/m := div_nonneg zero_le_one m0.le
    nlinarith only [a,b]
  let t (j:ℕ) (hj:j≤m) : ActualClockUnitInterval :=
    ⟨(j:ℝ)/m,div_nonneg (Nat.cast_nonneg j) m0.le,(div_le_one m0).2 (by exact_mod_cast hj)⟩
  have t0 : t 0 (Nat.zero_le m)=(⟨0,le_rfl,zero_le_one⟩:ActualClockUnitInterval) := by
    apply Subtype.ext
    simp [t]
  have t1 : t m (le_refl m)=(⟨1,zero_le_one,le_rfl⟩:ActualClockUnitInterval) :=
    Subtype.ext (div_self m0.ne')
  have ord (j:ℕ) (hj:j+1≤m) : (t j ((Nat.le_succ j).trans hj)).val≤(t (j+1) hj).val :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) m0.le
  have len (j:ℕ) (hj:j+1≤m) :
      (t (j+1) hj).val-(t j ((Nat.le_succ j).trans hj)).val=(1:ℝ)/m := by
    change ((j+1:ℕ):ℝ)/m-(j:ℝ)/m=(1:ℝ)/m
    rw [←sub_div,Nat.cast_succ,add_sub_cancel_left]
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp KC
  let nodes (n:ℕ) (i:Fin (m+1)) : K :=
    ⟨γ n (t i.val (Nat.le_of_lt_succ i.isLt)),InK n _⟩
  obtain ⟨v,σ,σm,vr⟩ := CompactSpace.tendsto_subseq nodes
  let p (j:ℕ) (hj:j≤m) : D := (v ⟨j,Nat.lt_succ_of_le hj⟩).val
  have pk (j:ℕ) (hj:j≤m) : p j hj∈K := (v ⟨j,Nat.lt_succ_of_le hj⟩).property
  have conv (j:ℕ) (hj:j≤m) : Tendsto (fun i=>γ (σ i) (t j hj)) atTop (𝓝 (p j hj)) := by
    let i:Fin (m+1):=⟨j,Nat.lt_succ_of_le hj⟩
    have CV : Continuous (fun v : Fin (m+1)→K=>(v i).val) := continuous_subtype_val.comp (continuous_apply i)
    exact CV.continuousAt.tendsto.comp vr
  have e0 : p 0 (Nat.zero_le m)=a := by
    have C := conv 0 (Nat.zero_le m)
    rw [t0] at C
    exact tendsto_nhds_unique C (A.comp σm.tendsto_atTop)
  have e1 : p m (le_refl m)=b := by
    have C := conv m (le_refl m)
    rw [t1] at C
    exact tendsto_nhds_unique C (B.comp σm.tendsto_atTop)
  have adj (j:ℕ) (hj:j+1≤m) :
      CausalIn g V D (p j ((Nat.le_succ j).trans hj)) (p (j+1) hj) := by
    let hj0 := (Nat.le_succ j).trans hj
    let l:=t j hj0
    let r:=t (j+1) hj
    let x:=p j hj0
    let y:=p (j+1) hj
    let f:=fun i=>γ (σ i) l
    let k:=fun i=>γ (σ i) r
    have F : Tendsto f atTop (𝓝 x) := conv j hj0
    have Q : Tendsto k atTop (𝓝 y) := conv (j+1) hj
    obtain ⟨u,BU⟩ := Boxes x (pk j hj0)
    have move (i:ℕ) (s:ActualClockUnitInterval) (S:s.val∈Icc l.val r.val) :
        dist (γ (σ i) s) (f i)<δ/2 := by
      have E : dist s l≤(1:ℝ)/m := by
        change dist s.val l.val≤_
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr S.1),←len j hj]
        exact sub_le_sub_right S.2 _
      exact ((Lip (σ i) s l).trans (mul_le_mul_of_nonneg_left E L0)).trans_lt sml
    have xN : x.val∈N u := BU (Metric.mem_ball_self δ0)
    have dxy : dist y x≤δ/2 := le_of_tendsto (Q.dist F)
      (Eventually.of_forall (fun i=>(move i r ⟨ord j hj,le_rfl⟩).le))
    have yN : y.val∈N u := BU (Metric.mem_ball.mpr (dxy.trans_lt (half_lt_self δ0)))
    apply actual_causal_limit_room_on_eventual_ambient_endpoints g V D (N u) (sub u)
      (room u) x y xN yN f k F Q
    filter_upwards [F (Metric.ball_mem_nhds x (half_pos δ0))] with i I
    have J (s:ActualClockUnitInterval) (S:s.val∈Icc l.val r.val) : (γ (σ i) s).val∈N u := by
      have H := (dist_triangle (γ (σ i) s) (f i) x).trans_lt
        (add_lt_add (move i s S) (Metric.mem_ball.mp I))
      apply BU
      apply Metric.mem_ball.mpr
      linarith only [H]
    exact ⟨J l ⟨le_rfl,ord j hj⟩,J r ⟨ord j hj,le_rfl⟩,CP (σ i) l r (ord j hj) (N u) J⟩
  have chain (j:ℕ) (hj:j≤m) : CausalIn g V D (p 0 (Nat.zero_le m)) (p j hj) := by
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih => exact (ih ((Nat.le_succ j).trans hj)).trans (adj j hj)
  have T:=chain m (le_refl m)
  rwa [e0,e1] at T

end
end EMClassification
#print axioms EMClassification.actual_compact_clocked_causal_words_limit_endpoints

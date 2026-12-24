import RAY_ACTUAL_LINEAR_SPRAY

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem LinearArc.covariant {G : Cov2} {O : Set SpaceTimeModel} {c W : ℝ → GeodesicState}
    (hW : LinearArc G c W) (hc : TrueGeodesicArc G O c (Icc 0 1)) (hg : RegularSpray G O)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hm : MetricConnectionAt G (c t).1) :
    CovDerivAt G c (fun s => (W s).1) (covVariation G (c t) (W t)) t ∧
    CovDerivAt G c (fun s => covVariation G (c s) (W s))
      (-chartR G (c t).1 (W t).1 (c t).2 (c t).2) t := by
  apply covVariation_jet hm hc ht
  exact (hW t ht).congr_deriv (spray_fderiv hm
    ((hg _ (hc t ht).1).differentiableAt (by decide)) (W t))

theorem zero_jet_terminal {f : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f 0 t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = f 1 := by
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h']
  have hs : Icc t 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ht.1 le_rfl
  obtain ⟨s,hv,he⟩ := exists_deriv_eq_slope f h'
    (fun r hr => (h _ (hs hr)).continuousAt.continuousWithinAt)
    (fun r hr => (h _ (hs (Ioo_subset_Icc_self hr))).differentiableAt.differentiableWithinAt)
  rw [(h _ (hs (Ioo_subset_Icc_self hv))).deriv] at he
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr h'.ne'))).symm

end
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)


abbrev varJ (W : ℝ → GeodesicState) (t : ℝ) := (W t).1
abbrev varD (W : ℝ → GeodesicState) (t : ℝ) := covVariation L.D.G (L.arc t) (W t)

variable {L} {W : ℝ → GeodesicState}

set_option maxRecDepth 3200 in
set_option maxHeartbeats 720000 in
theorem linear_cov (hW : LinearArc L.D.G L.arc W) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    CovDerivAt L.D.G L.arc (varJ W) (L.varD W t) t ∧
    CovDerivAt L.D.G L.arc (L.varD W)
      (-chartR L.D.G (L.path t) (varJ W t) (L.vel t) (L.vel t)) t := by
  have hg : RegularSpray L.D.G L.D.O :=
    actualWritten_regularSpray H.g H.g_smooth H.lorentz L.D.center L.D.sub
  have hm : MetricConnectionAt L.D.G (L.arc t).1 := (L.connection_near t ht).self_of_nhds
  unfold varJ varD vel path
  exact hW.covariant L.arc_true hg t ht hm

theorem linear_perp (hW : LinearArc L.D.G L.arc W)
    (h₁ : L.bm 1 (L.vel 1) (varJ W 1) = 0)
    (h₂ : L.bm 1 (L.vel 1) (L.varD W 1) = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, L.bm t (L.vel t) (varJ W t) = 0 := by
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r => L.bm r (L.vel r) (L.varD W r)) 0 s := by
    have he := L.arc_true.cov_pairing L.D.cone.metric (coordTensor_symm H.g H.lorentz _) hs
      (L.arc_true.velocity_parallel s hs) (linear_cov hW s hs).2
    have hg := L.connection_near s hs
    have hp := hg.self_of_nhds.perp hg (varJ W s) (L.vel s) (L.vel s)
    change L.bm s (L.vel s) (chartR L.D.G (L.path s) (varJ W s) (L.vel s) (L.vel s)) = 0 at hp
    rw [map_zero,zero_apply,zero_add,map_neg] at he
    exact (show HasDerivAt (fun r => L.bm r (L.vel r) (L.varD W r))
      (-L.bm s (L.vel s) (chartR L.D.G (L.path s) (varJ W s) (L.vel s) (L.vel s))) s
      from he).congr_deriv (by rw [hp,neg_zero])
  have hj (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r => L.bm r (L.vel r) (varJ W r)) 0 s := by
    have he := L.arc_true.cov_pairing L.D.cone.metric (coordTensor_symm H.g H.lorentz _) hs
      (L.arc_true.velocity_parallel s hs) (linear_cov hW s hs).1
    rw [map_zero,zero_apply,zero_add] at he
    have hz := (zero_jet_terminal hd _ hs).trans h₂
    exact (show HasDerivAt (fun r => L.bm r (L.vel r) (varJ W r)) (L.bm s (L.vel s) (L.varD W s)) s
      from he).congr_deriv hz
  exact fun t ht => (zero_jet_terminal hj t ht).trans h₁

theorem linear_jacobi {X Y P Q : SpaceTimeModel}
    (hW : LinearArc L.D.G L.arc W)
    (hX : varJ W 0 = L.srcWrite X) (hY : varJ W 1 = L.dstWrite Y)
    (hP : L.varD W 0 = L.srcWrite P) (hQ : L.varD W 1 = L.dstWrite Q)
    (h₁ : H.g (H.coverPoint x0 y) L.k1 Y = 0) (h₂ : H.g (H.coverPoint x0 y) L.k1 Q = 0) :
    L.Jacobi X Y P Q (varJ W) (L.varD W) := by
  have hf := linear_cov hW
  have hperp := linear_perp hW (by rw [hY,L.dst_pair_k];exact h₁)
    (by rw [hQ,L.dst_pair_k];exact h₂)
  refine ⟨⟨hX,hY,hperp,?_⟩,hP,hQ,fun t ht => (hf t ht).1,fun t ht => (hf t ht).2⟩
  have hj : ContinuousOn (varJ W) (Icc (0:ℝ) 1) :=
    fun t ht => by
      have d := (hf t ht).1
      unfold CovDerivAt at d
      exact d.continuousAt.continuousWithinAt
  have hd : ContinuousOn (L.varD W) (Icc (0:ℝ) 1) :=
    fun t ht => by
      have d := (hf t ht).2
      unfold CovDerivAt at d
      exact d.continuousAt.continuousWithinAt
  exact LegC1.mk' (hd.sub ((L.gamma_cont.clm_apply L.vel_cont).clm_apply hj)) (fun _ ht => (hf _ ht).1)

end NormalLeg
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.LinearArc.covariant
#print axioms EMClassification.zero_jet_terminal
#print axioms EMClassification.ClassificationInput.NormalLeg.linear_cov
#print axioms EMClassification.ClassificationInput.NormalLeg.linear_perp
#print axioms EMClassification.ClassificationInput.NormalLeg.linear_jacobi

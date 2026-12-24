import TOD2_NORM_SAME_TRANSVERSE_ABSORBED_STOKES_R2
import TOD2_NORM_PHYSICAL_PLANE_FINITE_ENERGY_R2

/-! Final logical reduction for the original null branch.
One and the same physical weighted lapse is consumed by
the upper and lower Stokes bounds. The plane can depend on
height; constants and the original phase cannot. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 4120
set_option maxHeartbeats 3600000

def normTrueNullPlaneP (Z δ:ℝ) (f:NormPlane→ℝ) (x:NormPlane) : ℝ :=
  normTransverseRadius Z x^(-1-δ/2:ℝ)*Real.sqrt (f x)

structure NormTrueNullPlaneReceipt (Z δ K C:ℝ) where
  f : NormPlane→ℝ
  g : NormPlane→ℝ
  m : ℝ
  a : ℝ
  U : ℝ
  G : ℝ
  f_cont : Continuous f
  g_cont : Continuous g
  f_pos : ∀x,0<f x
  f_integrable : Integrable (fun x=>f x*normTransverseWeight Z δ x)
  div_near : ∀x,|g x-δ*Z^δ*normTransverseWeight Z δ x|≤K*normTransverseWeight Z δ x
  m_pos : 0≤m
  a_pos : 0≤a
  U_pos : 0≤U
  G_pos : 0≤G
  p_exact : (normPhysicalPlaneL2 (normTrueNullPlaneP Z δ f))^2=∫x,f x*normTransverseWeight Z δ x
  a_price : a≤C*(m+normPhysicalPlaneL2 (normTrueNullPlaneP Z δ f))
  U_price : U≤C*Z^(-δ/2:ℝ)*(a+normPhysicalPlaneL2 (normTrueNullPlaneP Z δ f))
  m_price : m≤C*(normPhysicalPlaneL2 (normTrueNullPlaneP Z δ f)+Z^(-δ/2:ℝ)*U+(Z^(-δ/2:ℝ))^2*(m+a+normPhysicalPlaneL2 (normTrueNullPlaneP Z δ f)))
  G_price : G≤C*normPhysicalPlaneL2 (normTrueNullPlaneP Z δ f)
  stokes : |∫x,f x*g x|≤C*(U^2+2*a^2+m^2+G^2+2*(normPhysicalPlaneL2 (normTrueNullPlaneP Z δ f))^2)

theorem norm_true_null_phase_excluded_by_actual_height_receipts
    (Z₀ δ K C:ℝ) (d:0<δ) (c:1≤C)
    (produce:∀Z:ℝ,Z₀≤Z→0<Z→Nonempty (NormTrueNullPlaneReceipt Z δ K C)) : False := by
  let Z₁ := max Z₀ 1
  have h (Z:ℝ) (hZ:Z₁≤Z) : Nonempty (NormTrueNullPlaneReceipt Z δ K C) :=
    produce Z ((le_max_left _ _).trans hZ) (zero_lt_one.trans_le ((le_max_right _ _).trans hZ))
  let choose (Z:ℝ) : Option (NormTrueNullPlaneReceipt Z δ K C) :=
    if hh:Z₁≤Z then some (Classical.choice (h Z hh)) else none
  let f := fun Z:ℝ=>((choose Z).map NormTrueNullPlaneReceipt.f).getD (fun _=>0)
  let g := fun Z:ℝ=>((choose Z).map NormTrueNullPlaneReceipt.g).getD (fun _=>0)
  let m := fun Z:ℝ=>((choose Z).map NormTrueNullPlaneReceipt.m).getD 0
  let a := fun Z:ℝ=>((choose Z).map NormTrueNullPlaneReceipt.a).getD 0
  let U := fun Z:ℝ=>((choose Z).map NormTrueNullPlaneReceipt.U).getD 0
  let G := fun Z:ℝ=>((choose Z).map NormTrueNullPlaneReceipt.G).getD 0
  let P := fun Z:ℝ=>((choose Z).map (fun q=>normPhysicalPlaneL2 (normTrueNullPlaneP Z δ q.f))).getD 0
  apply norm_same_transverse_positive_stokes_excludes f g m a U G P Z₁ δ K C d c
  intro Z hZ _
  have Zq : choose Z=some (Classical.choice (h Z hZ)) := by unfold choose; rw [dite_eq_left hZ]
  let q := Classical.choice (h Z hZ)
  change choose Z=some q at Zq
  dsimp only [f,g,m,a,U,G,P]
  simp only [Zq,Option.map_some,Option.getD_some]
  exact ⟨q.f_cont,q.g_cont,q.f_pos,q.f_integrable,q.div_near,q.m_pos,q.a_pos,q.U_pos,q.G_pos,
    norm_physical_plane_l2_nonneg _,q.p_exact,q.a_price,q.U_price,q.m_price,q.G_price,q.stokes⟩

end
end EMClassification
#print axioms EMClassification.norm_true_null_phase_excluded_by_actual_height_receipts

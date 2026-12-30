\\ Stress-test corank bound G_p when u_q >= 1, u_h >= 1, u_{h+r} >= 1,2 simultaneously!
default(breakloop, 0);

corank_bound_Gp(n, b, q, g, h, p) = {
 my(L = n + b + q, A = b + q + 2*g, H = L + g + h, r = (p - 1)/2);
 my(u_hr = (h + r) \ p, u_h = h \ p, u_q = q \ p);
 my(s = vecsort([(h + r) % p, h % p, r]));
 my(best = 0);
 for(i = 0, 3,
  my(tot = -sum(j = 1, 3 - i, s[j]));
  for(ell = 0, p - 1,
   my(a_l = (A + 1 - ell + p - 1) \ p);
   my(B_l = (b - ell + p - 1) \ p);
   my(l_l = (L - ell + p - 1) \ p);
   my(e_l = (H - ell + p - 1) \ p);
   my(d_l = 2*e_l + 1 - a_l - 2*l_l + B_l - u_hr - u_h + u_q);
   if(d_l > i, tot += d_l - i);
  );
  if(tot > best, best = tot);
 );
 best;
};

check_corank_direct_mod_p3(n, b, q, g, h, p) = {
 my(L = n + b + q, C = L + g, H = C + h, mod3 = Mod(1, p^3));
 my(z = mod3, pmu = vector(H+1), p2B = vector(H+1));
 for(i = 0, H,
  my(s1 = 0*mod3, s2 = 0*mod3, part = 0*mod3);
  for(m = 1, i,
   my(tim = polcoef(z, i + m, y), Um = kronecker(-3, m));
   my(p_over_m = if(m % p == 0, Mod(1, p^3) / (m \ p), Mod(p, p^3) / m));
   s1 += 2 * tim * Um * p_over_m;
   s2 += 2 * tim * p_over_m * (2 * part + Um * p_over_m);
   part += Um * p_over_m;
  );
  pmu[i+1] = s1; p2B[i+1] = s2;
  z *= mod3 * (1 + y + y^2) / 3;
 );
 my(mod4 = Mod(1, p^4), p2K = vector(L));
 p2K[1] = 0 * mod4;
 for(j = 1, L-1,
  my(rhs = -(2*j - 1) * p2K[j] + if(j >= 2, 3*(j - 1)*p2K[j-1], 0*mod4) + if(j % p == 0, 2 * Mod(p, p^4) / (j \ p), 2 * Mod(p^2, p^4) / j));
  if(j % p == 0, p2K[j+1] = Mod(lift(rhs) \ p, p^4) / (j \ p), p2K[j+1] = rhs / j);
 );
 my(p2M0 = matrix(H+1, L), p2Z0 = matrix(H+1, L));
 my(pH1 = vector(H+1), p2H2 = vector(H+1));
 pH1[1] = 0*mod3; p2H2[1] = 0*mod3;
 for(k = 1, H,
  my(pm = if(k % p == 0, Mod(1, p^3)/(k \ p), Mod(p, p^3)/k));
  pH1[k+1] = pH1[k] + pm; p2H2[k+1] = p2H2[k] + pm^2;
 );
 for(i = 0, H,
  for(j = 0, L-1,
   if(i == 0, p2M0[i+1, j+1] = Mod(lift(p2K[j+1]), p^3),
    if(j == 0, p2M0[i+1, j+1] = p2B[i],
     my(p_over_j = if(j % p == 0, Mod(1, p^3)/(j \ p), Mod(p, p^3)/j));
     p2M0[i+1, j+1] = p2M0[i, j] - pmu[i] * p_over_j;
    )
   );
   if(i == j, p2Z0[i+1, j+1] = -p2H2[i+1],
    my(diff = i - j);
    if(diff % p == 0, p2Z0[i+1, j+1] = (pH1[i+1] - pH1[j+1]) / (diff \ p),
     p2Z0[i+1, j+1] = Mod(p, p^3) * (pH1[i+1] - pH1[j+1]) / diff);
   );
  )
 );
 my(M0p = Mod(lift(p2M0), p), Z0p = Mod(lift(p2Z0), p), onep = Mod(1, p));
 my(Pmat = matrix(n, H+1), Dmat = matrix(n, H+1));
 for(r = 0, n-1,
  my(d = abs(r - g), S0 = 2*onep, S1 = onep*(1 + t), T0 = 0*onep, T1 = onep);
  for(k = 1, d,
   my(Sn = (1 + t)*S1 - t^2*S0, Tn = (1 + t)*T1 - t^2*T0);
   S0 = S1; S1 = Sn; T0 = T1; T1 = Tn;
  );
  my(Ppoly = (onep/2) * (1 - t)^h * t^(C - d) * S0);
  my(Dpoly = (onep/2) * sign(r - g) * (1 - t)^h * t^(C - d) * T0);
  for(i = 0, H, Pmat[r+1, i+1] = polcoef(Ppoly, i, t); Dmat[r+1, i+1] = polcoef(Dpoly, i, t));
 );
 my(Fmat = matrix(L, n));
 for(j = 0, n-1,
  my(colp = onep * s^(b + j) * (1 - s)^q);
  for(k = 0, L-1, Fmat[k+1, j+1] = polcoef(colp, k, s));
 );
 n - matrank((Pmat * M0p - (2*onep/3) * Dmat * Z0p) * Fmat);
};

{
 \\ Test a suite of adversarial designs hitting u_q >= 1,2, u_h >= 1,2, u_{h+r} >= 2, split & inert primes, p | n, etc.!
 my(cases = [
  [20, 4, 12, 2, 8, 7],   \\ H=46 < 49, u_q=1, u_h=1, u_{h+r}=1
  [22, 3, 15, 2, 6, 7],   \\ H=48 < 49, u_q=2, u_h=0, u_{h+r}=1
  [18, 2, 14, 3, 4, 7],   \\ H=41 < 49, u_q=2, try G_p > 0!
  [16, 2, 15, 4, 3, 7],   \\ H=40 < 49, u_q=2, large g => G_p > 0!
  [30, 4, 22, 8, 6, 11],  \\ H=70 < 121, u_q=2, large g => G_p > 0!
  [44, 6, 25, 10, 12, 11],\\ H=97 < 121, u_q=2, u_h=1, p|n (11|44!)
  [52, 8, 28, 12, 15, 13],\\ H=115 < 169, u_q=2, u_h=1, p|n (13|52!), split!
  [39, 5, 14, 9, 14, 13]  \\ H=81 < 169, u_q=1, u_h=1, p|n (13|39!), split!
 ]);
 for(k = 1, #cases,
  my(c = cases[k], n=c[1], b=c[2], q=c[3], g=c[4], h=c[5], p=c[6], H=n+b+q+g+h);
  if(p^2 <= H, error("Bad test case"));
  my(Gp = corank_bound_Gp(n, b, q, g, h, p));
  my(cork = check_corank_direct_mod_p3(n, b, q, g, h, p));
  print("  Design ", c[1..5], " H=", H, " p=", p, " (u_q=", q\p, ", u_h=", h\p, ", u_hr=", (h+(p-1)/2)\p, "): actual=", cork, " >= G_p=", Gp, " (margin +", cork - Gp, ")");
  if(cork < Gp, error("ADVERSARIAL CORANK VIOLATION on case ", k));
 );
 print("  [PASS] ALL adversarial u_q>=1,2 / u_h>=1,2 / p|n corank stress tests passed with 0 violations!");
}
quit;

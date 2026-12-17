# 椭圆整除序列的关联问题（EDS Association，限制版）

## 输入与记号

给定素域 $\mathbb F_p$ 上的椭圆曲线 $E$ 及两点 $P,Q\in E(\mathbb F_p)$。记 $\mathcal O$ 为群单位元，$r=\operatorname{ord}(P)$，且已知 $Q\in\langle P\rangle\setminus\{\mathcal O\}$。

要求曲线 $E$ 具有短 Weierstrass 形式

$$
E:\quad y^2=x^3+Ax+B,
$$

其中

$$
4A^3+27B^2\not\equiv0\pmod p.
$$

令 $\psi_n$ 为该方程的第 $n$ 个标准除法多项式。与 $E,P$ 关联的椭圆整除序列记为 $W_{E,P}(n)=\psi_n(P)$。

## 五个条件

1. $p$ 为素数，且 $p\equiv 3\pmod 4$。
2. 椭圆曲线的有理点群阶 $\#E(\mathbb F_p)$ 为大于 $3$ 的素数。
3. 基点 $P$ 的阶 $r=\#E(\mathbb F_p)$，即余因子 $h=\#E(\mathbb F_p)/r=1$。
4. $r\nmid(p-1)$ 且 $r\ne p$，其中 $r\ne p$ 用于排除异常曲线。
5. $\phi(P)$ 在 $\mathbb F_p$ 中是二次非剩余，即 $\chi_p(\phi(P))=-1$。

其中，$\chi_p$ 为 $\mathbb F_p^\times$ 上的二次特征，对平方元取 $+1$，对非平方元取 $-1$。第五个条件中的归一化因子定义为

$$
\phi(P)=
\left(\frac{W_{E,P}(p-1)}{W_{E,P}(p-1+r)}\right)^d,
\qquad d=(r^2)^{-1}\bmod(p-1).
$$

## 计算目标

设 $k$ 为满足 $Q=[k]P$ 且 $1\le k<r$ 的唯一整数。输入中未给出 $k$ 或 $W_{E,P}(k)$。

对每个满足上述条件的输入，求出与 $Q$ 对应的序列项在 $\mathbb F_p$ 中的值，即输出

$$
\boxed{W_{E,P}(k)=\psi_k(P)\in\mathbb F_p^\times}.
$$
